#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Focused end-to-end checks for the optional exact shared-object memory layer."""
import argparse
import json
import os
import re
import subprocess
import time
from pathlib import Path
from check_symbolic import PRELUDE, ROOT, reader_writer as scalar_reader_writer

def reader_writer(*args, **kwargs):
    return scalar_reader_writer(*args, **kwargs).replace("worker(void *p)", "worker(void *unused)")

CASES = {
    'alias_safe': ('TRUE', 'int x; int *p=&x; int main(void) { *p=7; if(x!=7) __VERIFIER_error(); }'),
    'alias_bug': ('FALSE', 'int x; int *p=&x; int main(void) { *p=7; if(x==7) __VERIFIER_error(); }'),
    'publication_safe': ('TRUE', reader_writer('x=7; p=&x;', 'int *q=p; if(q) { int a=*q; if(a!=7) __VERIFIER_error(); }', 'int x; int *p;')),
    'publication_bug': ('FALSE', reader_writer('p=&x; x=7;', 'int *q=p; if(q) { int a=*q; if(a==0) __VERIFIER_error(); }', 'int x; int *p;')),
    'stale_alias_safe': ('TRUE', reader_writer('*p=1;', 'int *q=p; int a=*q; int b=x; if(a==1 && b==0) __VERIFIER_error();', 'int x; int *p=&x;')),
    'two_targets_safe': ('TRUE', reader_writer('if(__VERIFIER_nondet_int()) p=&x; else p=&y;', 'int *q=p; if(q) { int a=*q; if(a!=1 && a!=2) __VERIFIER_error(); }', 'int x=1,y=2; int *p;')),
    'two_targets_bug': ('FALSE', reader_writer('if(__VERIFIER_nondet_int()) p=&x; else p=&y;', 'int *q=p; if(q) { int a=*q; if(a==2) __VERIFIER_error(); }', 'int x=1,y=2; int *p;')),
    'field_safe': ('TRUE', reader_writer('p->a=3;', 'int a=s.b; if(a!=2) __VERIFIER_error();', 'struct S { int a; int b; }; struct S s={1,2}; struct S *p=&s;')),
    'field_bug': ('FALSE', reader_writer('p->a=3;', 'int a=s.a; if(a==3) __VERIFIER_error();', 'struct S { int a; int b; }; struct S s={1,2}; struct S *p=&s;')),
    'field_address_safe': ('TRUE', 'struct S { char c; int a; }; struct S s; int *p=&s.a; int main(void){*p=4; if(s.a!=4) __VERIFIER_error();}'),
    'nested_struct_safe': ('TRUE', 'struct I { int a; }; struct O { char c; struct I i; int b; }; struct O s={1,{2},3}; int main(void){int *p=&s.i.a; *p=7; if(s.i.a!=7) __VERIFIER_error(); if(s.b!=3) __VERIFIER_error();}'),
    'double_indirection': ('TRUE', 'int x; int *p=&x; int **q=&p; int main(void){**q=8; if(x!=8) __VERIFIER_error();}'),
    'target_guard_correlation': ('TRUE', reader_writer('if(__VERIFIER_nondet_int()) {x=1; p=&x;} else {y=2; p=&y;}', 'int *q=p; if(q) {int a=*q; if(q==&x && a!=1) __VERIFIER_error(); if(q==&y && a!=2) __VERIFIER_error();}', 'int x,y; int *p;')),
    'unsequenced_address_value': ('UNKNOWN', 'int x,y; int *p=&x; int main(void){*p=y;}'),
    'unsequenced_call_destination': ('UNKNOWN', 'int x,y; int *p=&x; int f(void){p=&y; return 7;} int main(void){*p=f();}'),
    'local_pointer_call_safe': ('TRUE', 'int x; void put(int *q){*q=9;} int main(void){put(&x); if(x!=9) __VERIFIER_error();}'),
    'function_pointer_storage': ('TRUE', 'void f(void){} void (*p)(void)=f; int main(void){if(!p) __VERIFIER_error();}'),
    'null_access': ('UNKNOWN', 'int *p; int main(void){int a=*p; if(a==3) __VERIFIER_error();}'),
    'partial_invalid_target': ('UNKNOWN', 'int x; int *p; int main(void){if(__VERIFIER_nondet_int()) p=&x; *p=1;}'),
    'integer_cast': ('UNKNOWN', 'int main(void){int *p=(int*)123; *p=1;}'),
    'incompatible_access': ('UNKNOWN', 'long x; int main(void){int *p=(int*)&x; *p=1;}'),
    'local_address': ('UNKNOWN', 'int main(void){int x; int *p=&x; *p=1;}'),
    'pointer_arithmetic': ('UNKNOWN', 'int x; int main(void){int *p=&x; p++; *p=1;}'),
    'incompatible_struct_owner': ('UNKNOWN', 'int x; struct S {int a;}; int main(void){struct S *p=(struct S*)&x; p->a=1;}'),
    'null_field_address': ('UNKNOWN', 'struct S {int a; int b;}; struct S *p; int main(void){int *q=&p->b;}'),
    'qualified_alias': ('TRUE', 'volatile int x; int main(void){const volatile int *p=&x; int a=*p; if(a!=0) __VERIFIER_error();}'),
    'union_overlap': ('UNKNOWN', 'union U {int a; long b;}; union U u; int main(void){u.a=1;}'),
}
HEAP='extern void *malloc(unsigned long); extern void free(void*); struct S {int a; int b;}; struct S *p; '
for bug in [False, True]:
    CASES['heap_bug' if bug else 'heap_safe'] = ('FALSE' if bug else 'TRUE', HEAP + '''
void *worker(void *arg){p->a=7; return 0;}
int main(void){p=malloc(sizeof(struct S)); if(!p) return 0; p->a=1; p->b=2;
pthread_t t; pthread_create(&t,0,worker,0); pthread_join(t,0);
int a=p->a; int b=p->b; if(CONDITION) __VERIFIER_error();}
'''.replace('CONDITION', 'a==7 && b==2' if bug else 'a!=7 || b!=2'))
CASES['failed_allocation_not_live'] = ('UNKNOWN', 'extern void *malloc(unsigned long); struct P {int *q;}; struct P *p; int *r; int main(void){p=malloc(sizeof(struct P)); r=malloc(sizeof(int)); if(p && !r){int *q=p->q; *q=7; __VERIFIER_error();}}')
CASES['malloc_failure'] = ('FALSE', HEAP+'int main(void){p=malloc(sizeof(struct S)); if(!p) __VERIFIER_error();}')
CASES['distinct_allocations'] = ('TRUE', HEAP+'int main(void){int *a=malloc(sizeof(int)); int *b=malloc(sizeof(int)); if(a && b) {if(a==b) __VERIFIER_error(); *a=3; *b=4; if(*a!=3) __VERIFIER_error();}}')
CASES['heap_uninitialized_stable'] = ('TRUE', HEAP+'int main(void){int *p=malloc(sizeof(int)); if(!p) return 0; int a=*p; int b=*p; if(a!=b) __VERIFIER_error();}')
CASES['repeated_allocation'] = ('UNKNOWN', HEAP+'int main(void){for(int i=0;i<2;i++) p=malloc(sizeof(struct S));}')
CASES['allocation_after_spawn'] = ('UNKNOWN', HEAP+'void *f(void *p){return 0;} int main(void){pthread_t t; pthread_create(&t,0,f,0); p=malloc(sizeof(struct S));}')
CASES['free_unsupported'] = ('UNKNOWN', HEAP+'int main(void){p=malloc(sizeof(struct S)); free(p);}')


# In these tests the worker receives its pointer through pthread_create, including a
# shared pointer read. Two different objects use the same BnB field region.
BNB_CASES = {}
for bug in (False, True):
    BNB_CASES['argument_bug' if bug else 'argument_safe'] = ('FALSE' if bug else 'TRUE', """
struct S { int a; }; struct S first,second; struct S *p;
void *worker(void *arg) { struct S *s=arg; s->a=7; return 0; }
int main(void) {
  pthread_t t;
  if (__VERIFIER_nondet_int()) p=&first; else p=&second;
  pthread_create(&t,0,worker,p); pthread_join(t,0);
  struct S *q=p;
  int a=first.a; int b=second.a;
  if (q==&first && (a!=7 || b!=0)) __VERIFIER_error();
  if (q==&second && (CONDITION)) __VERIFIER_error();
}
""".replace('CONDITION', 'a==0 && b==7' if bug else 'a!=0 || b!=7'))
BNB_CASES['same_region_latest'] = ('TRUE', """
int x,y; int *p;
int main(void) {
  if (__VERIFIER_nondet_int()) p=&x; else p=&y;
  int *q=p;
  *q=7; x=8;
  int v=*q;
  if (q==&x && v!=8) __VERIFIER_error();
  if (q==&y && v!=7) __VERIFIER_error();
}
""")
BNB_CASES['atomic_alias'] = ('TRUE', reader_writer(
    '__VERIFIER_atomic_begin(); *p=7; *p=8; __VERIFIER_atomic_end();',
    'int a=x; if(a==7) __VERIFIER_error();', 'int x; int *p=&x;'))


BNB_CASES.update({
    'designated': ('TRUE', """
        struct S { int a,b,c,d; }; struct S s={.c=3,4,.a=1};
        int main(void) {
          if(s.a!=1 || s.b!=0 || s.c!=3 || s.d!=4) __VERIFIER_error();
        }"""),
    'designated_callback': ('FALSE', """
        void cb(void) {}
        struct Ops { int ignored; void (*f)(void); }; struct Ops ops={.f=cb};
        int main(void) { if(ops.f && !ops.ignored) __VERIFIER_error(); }"""),
    'literal_variadic': ('TRUE', """
        struct S { const char *name; }; struct S s={.name="nvram"};
        int log_name(const char *arg, ...){return arg!=0;}
        int main(void){ if(!log_name(s.name, "arg")) __VERIFIER_error(); }"""),
    'literal_access': ('UNKNOWN', """
        int main(void){const char *s="nvram"; char a=*s;}"""),
    'opaque_pointer': ('TRUE', """
        extern void *malloc(unsigned long); struct K { union { int x; long y; } u; };
        int consume(struct K *p){return p!=0;}
        int main(void){struct K *p=malloc(sizeof(struct K));
          if(p && !consume(p)) __VERIFIER_error();}"""),
    'opaque_access': ('UNKNOWN', """
        extern void *malloc(unsigned long); struct K { int a; union { int x; long y; } u; };
        int main(void){struct K *p=malloc(sizeof(struct K)); if(p) p->a=1;}"""),
    'nondet_store': ('TRUE', """
        int x; int *p=&x;
        int main(void){ *p=__VERIFIER_nondet_int(); if(x!=*p) __VERIFIER_error(); }"""),
    'argument_order': ('FALSE', reader_writer('x=1; y=1;', 'f(y,x);',
        'int x,y; void f(int a,int b){if(a>b) __VERIFIER_error();}')),
    'binary_order': ('FALSE', reader_writer('x=1; y=1;', 'if(y>x) __VERIFIER_error();')),
    'nested_order': ('FALSE', reader_writer('x=1; y=1;', 'f(y-x,z);',
        'int x,y,z; void f(int a,int b){if(a>b) __VERIFIER_error();}')),
    'one_past': ('TRUE', """
        int x;
        int main(void){int *p=&x; ++p; if(p-&x!=1 || &x-p!=-1) __VERIFIER_error();
          p--; *p=4; if(x!=4) __VERIFIER_error();}"""),
    'invalid_difference': ('UNKNOWN', """
        char x,y; int main(void){long n=&x-&y;}"""),
    'oversized_displacement': ('UNKNOWN', """
        char x; int main(void){char *p=&x; p=p+4294967297ULL;}"""),
    'one_byte_overrun': ('UNKNOWN', """
        extern void *malloc(unsigned long);
        int main(void){char *p=malloc(sizeof(char)); if (p) {++p; ++p;} }"""),
    'one_byte_ok': ('TRUE', """
        extern void *malloc(unsigned long);
        int main(void){char *p=malloc(sizeof(char)); if(p) {char *q=p; ++q;
           if(q-p!=1) __VERIFIER_error();}}"""),
})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--ordering', choices=['graph-boundary','baseline','indexed'])
    parser.add_argument('--bnb', action='store_true', help='use the exact BnB UF backend')
    parser.add_argument('--machine-model', default='Linux64', choices=['Linux64','Linux32'])
    parser.add_argument('cases', nargs='*')
    args=parser.parse_args()
    args.ordering = args.ordering or ('indexed' if args.bnb else 'graph-boundary')
    args.output = args.output.resolve()
    args.output.mkdir(parents=True,exist_ok=True)
    rows=[]
    env=os.environ.copy()
    for key in ['JAVA_TOOL_OPTIONS','JDK_JAVA_OPTIONS','_JAVA_OPTIONS','CPACHECKER_ARGUMENTS','CLASSPATH']:
        env.pop(key,None)
    env['JAVA_TOOL_OPTIONS']=f'-Dsymbolic.experiment={args.ordering} -Dsymbolic.pruning=none -Dsymbolic.projectValueQueries=false -Dsymbolic.historyAbstraction=none'
    if args.bnb:
        env['JAVA_TOOL_OPTIONS'] += ' -Dsymbolic.crosscheck=true'
    config = 'symbolicThreadBnB.properties' if args.bnb else 'symbolicThreadModular.properties'
    cases = {**CASES, **BNB_CASES} if args.bnb else CASES
    for name in args.cases or cases:
        expected,body=cases[name]
        folder=args.output/name;folder.mkdir(exist_ok=True)
        source=folder/'input.c';source.write_text(PRELUDE+body)
        cmd=[str(ROOT/'bin/cpachecker'),'--config',str(ROOT/'config'/config),
             '--option','cpa.symbolicThread.sharedMemory=true','--option','limits.time.cpu=30s',
             '--option','analysis.machineModel='+args.machine_model,
             '--output-path',str(folder/'output'),'--stats',str(source.resolve())]
        start=time.monotonic()
        run=subprocess.run(cmd,cwd=folder.resolve(),env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=90)
        log=run.stdout;(folder/'run.log').write_text(log)
        verdict=re.search(r'Verification result: (TRUE|FALSE|UNKNOWN)',log)
        analysis=re.search(r'Time for Analysis:\s*([\d.]+)',log)
        row=dict(case=name,expected=expected,actual=verdict[1] if verdict else 'ERROR',
                 analysis_seconds=float(analysis[1]) if analysis else None,wall_seconds=round(time.monotonic()-start,3),
                 reasons=[x.strip() for x in log.splitlines() if 'Incomplete reasons:' in x or 'memory access at' in x],command=cmd)
        rows.append(row);(args.output/'results.json').write_text(json.dumps(rows,indent=2))
        print(json.dumps({k:v for k,v in row.items() if k!='command'}),flush=True)
        assert row['actual']==expected, (name,expected,row['actual'],folder/'run.log')
        if expected=='FALSE': assert 'Concurrent execution from SMT model:' in log

if __name__=='__main__': main()

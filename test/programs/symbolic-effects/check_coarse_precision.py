#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""End-to-end regression for the source-free pass and causal site refinement."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from check_shared_memory import CASES as MEMORY
from check_symbolic import CASES, PRELUDE, ROOT

BODY = """
pthread_mutex_t m;
int x;
void *worker(void *p) {
  pthread_mutex_lock(&m);
  x=1;
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t a,b;
  pthread_create(&a,0,worker,0);
  pthread_create(&b,0,worker,0);
  pthread_join(a,0);
  pthread_join(b,0);
  if (x != 1) __VERIFIER_error();
  return 0;
}
"""
INPUTS = {
    'joins_safe': ('TRUE', BODY),
    'joins_bug': ('FALSE', BODY.replace('!=', '==')),
    'two_paths': ('TRUE', '''
        int x;
        int main(void) {
          if (__VERIFIER_nondet_int()) {
            x = 1;
            if (x != 1) __VERIFIER_error();
          } else {
            x = 2;
            if (x != 2) __VERIFIER_error();
          }
          return 0;
        }'''),
    'local_copy': ('TRUE', """
    int main(void) {
      int x = __VERIFIER_nondet_int();
      int y = x;
      if (x != y) __VERIFIER_error();
      return 0;
    }
"""),
    'atomic_safe': CASES['atomic_safe'],
    'alias_safe': MEMORY['alias_safe'],
    'heap_bug': MEMORY['heap_bug'],
    'allocation_after_spawn': MEMORY['allocation_after_spawn'],
    'repeated_allocation': MEMORY['repeated_allocation'],
}
INPUTS['joins_bug_block'] = INPUTS['joins_bug']
INPUTS['two_paths_limited'] = INPUTS['two_paths']
INPUTS['local_copy_block'] = INPUTS['local_copy']
OPTIONS = {
    'joins_bug_block': ['--batch-size', '2', '--coarse-block-size', '8'],
    'two_paths_limited': ['--batch-size', '1'],
    'local_copy_block': ['--coarse-block-size', '32'],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True, help='fresh output directory')
    parser.add_argument('cases', nargs='*')
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    for name in args.cases or INPUTS:
        expected, code = INPUTS[name]
        source = output / (name + '.c')
        source.write_text(PRELUDE + code)
        folder = output / name
        proc = subprocess.run([sys.executable, str(ROOT / 'scripts/symbolic-bnb.py'), str(source),
                               '--output', str(folder), '--coarse-precision', 'batch', '--crosscheck',
                               *OPTIONS.get(name, [])])
        if proc.returncode != (2 if expected == 'UNKNOWN' else 0):
            raise RuntimeError(f'{name} returned exit code {proc.returncode}')
        rows = json.loads((folder / 'results.json').read_text())
        if rows[-1]['verdict'] != expected:
            raise RuntimeError(f'{name} expected {expected}')
        if name == 'two_paths' and (rows[0]['rejected'] < 2 or len(rows) != 2):
            raise RuntimeError('Both rejected paths should refine in one restart')
        if name == 'two_paths_limited' and [r['rejected'] for r in rows] != [1, 1, 0]:
            raise RuntimeError('Expected one rejected path per restart')
        if name == 'local_copy' and not rows[0]['rejected']:
            raise RuntimeError('Per-edge projection should forget the copy')
        if name == 'local_copy_block' and (len(rows) != 1 or rows[0]['rejected']):
            raise RuntimeError('The copy should survive until the guard')
        if name.startswith('joins_'):
            if not (rows[0]['abstract_locks'] and rows[0]['rejected'] and rows[0]['requested']):
                raise RuntimeError(f'{name} did not defer and refine lock sources')
            if rows[0]['verdict'] != 'UNKNOWN' or not rows[-1]['tracked']:
                raise RuntimeError(f'{name} missing restart')
        for prev, cur in zip(rows, rows[1:]):
            if prev['tracked'] + prev['requested'] != cur['tracked'] or cur['predicates']:
                raise RuntimeError(f'{name} failed to load the refined site precision')
        print(name, expected, len(rows), 'passes', flush=True)


if __name__ == '__main__':
    main()

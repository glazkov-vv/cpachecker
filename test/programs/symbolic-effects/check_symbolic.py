#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""End-to-end checks for exact thread-modular effects; run after building CPAchecker."""
import argparse
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PRELUDE = r"""
typedef unsigned long pthread_t;
typedef int pthread_mutex_t;
extern int pthread_create(pthread_t *, const void *, void *(*)(void *), void *);
extern int pthread_join(pthread_t, void **);
extern int pthread_mutex_lock(pthread_mutex_t *);
extern int pthread_mutex_unlock(pthread_mutex_t *);
extern void __VERIFIER_error(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int);
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
"""


def reader_writer(writer, reader, declarations="int x, y;", joins=False):
    return declarations + "\nvoid *worker(void *p) { " + writer + " return 0; }\n" + (
        "int main(void) { pthread_t t; pthread_create(&t, 0, worker, 0); "
        + ("pthread_join(t, 0); " if joins else "") + reader + " return 0; }\n")


CASES = {
    "message_passing_safe": ("TRUE", reader_writer("x = 1; y = 1;", "int a = y; int b = x; if (a == 1 && b == 0) __VERIFIER_error();")),
    "message_passing_bug": ("FALSE", reader_writer("x = 1; y = 1;", "int a = y; int b = x; if (a == 1 && b == 1) __VERIFIER_error();")),
    "repeated_observation": ("FALSE", reader_writer("x = 1;", "int a = x; int b = x; if (a == 1 && b == 1) __VERIFIER_error();")),
    "stale_read_safe": ("TRUE", reader_writer("x = 1;", "int a = x; int b = x; if (a == 1 && b == 0) __VERIFIER_error();")),
    "later_occurrence": ("FALSE", reader_writer("for (int i = 1; i <= 2; i++) x = i;", "int a = x; int b = x; if (a == 1 && b == 2) __VERIFIER_error();")),
    "exclusive_branches": ("TRUE", reader_writer("if (__VERIFIER_nondet_int()) x = 1; else y = 1;", "int a = x; int b = y; if (a == 1 && b == 1) __VERIFIER_error();")),
    "shared_source_choice": ("TRUE", reader_writer("int a = __VERIFIER_nondet_int(); x = a; y = a;", "int a = x; int b = y; if (a == 1 && b == 2) __VERIFIER_error();")),
    "latest_write_in_prefix": ("TRUE", reader_writer("x = 1; x = 2; y = 1;", "int a = y; int b = x; if (a == 1 && b == 1) __VERIFIER_error();")),
    "atomic_safe": ("TRUE", reader_writer("__VERIFIER_atomic_begin(); x = 1; y = 1; __VERIFIER_atomic_end();", "int a = x; int b = y; if (a == 1 && b == 0) __VERIFIER_error();")),
    "non_atomic_bug": ("FALSE", reader_writer("x = 1; y = 1;", "int a = x; int b = y; if (a == 1 && b == 0) __VERIFIER_error();")),
    "atomic_local_read": ("FALSE", reader_writer("__VERIFIER_atomic_begin(); x = 1; int a = x; if (a == 1) __VERIFIER_error(); __VERIFIER_atomic_end();", "")),
    "join_safe": ("TRUE", reader_writer("x = 7;", "if (x != 7) __VERIFIER_error();", joins=True)),
    "join_bug": ("FALSE", reader_writer("x = 7;", "if (x == 7) __VERIFIER_error();", joins=True)),
    "source_read_value": ("FALSE", reader_writer("int a = x; y = a + 1;", "x = 2; int b = y; x = 100; if (b == 3) __VERIFIER_error();")),
    "helper_return": ("FALSE", "int inc(int a) { return a + 1; } int main(void) { int b = inc(4); if (b == 5) __VERIFIER_error(); return 0; }"),
    "unsigned_wrap": ("FALSE", "int main(void) { unsigned int x = 4294967295U; x = x + 1; if (x == 0) __VERIFIER_error(); return 0; }"),
    "narrow_cast": ("FALSE", "int main(void) { unsigned char x = (unsigned char)257; if (x == 1) __VERIFIER_error(); return 0; }"),
    "bounded_loop": ("UNKNOWN", "int main(void) { while (1) {} return 0; }"),
    "unsupported_array": ("UNKNOWN", "int a[2]; int main(void) { a[1] = 3; if (a[1] == 4) __VERIFIER_error(); return 0; }"),
    "unsupported_external": ("UNKNOWN", "extern void opaque(void); int main(void) { opaque(); return 0; }"),
    "unlocked_mutex_observer": ("FALSE", reader_writer("pthread_mutex_lock(&m); x = 1; y = 1; pthread_mutex_unlock(&m);", "int a = x; int b = y; if (a == 1 && b == 0) __VERIFIER_error();", "int x, y; pthread_mutex_t m;")),
    "locked_mutex_observer": ("TRUE", reader_writer("pthread_mutex_lock(&m); x = 1; y = 1; pthread_mutex_unlock(&m);", "pthread_mutex_lock(&m); int a = x; int b = y; if (a == 1 && b == 0) __VERIFIER_error(); pthread_mutex_unlock(&m);", "int x, y; pthread_mutex_t m;")),
}

for locked in [False, True]:
    body = ("pthread_mutex_lock(&m); " if locked else "") + "x = x + 1; " + ("pthread_mutex_unlock(&m); " if locked else "")
    CASES["mutex_safe" if locked else "lost_update_bug"] = (
        "TRUE" if locked else "FALSE",
        "int x; pthread_mutex_t m; void *worker(void *p) { " + body + " return 0; } "
        "int main(void) { pthread_t a, b; pthread_create(&a, 0, worker, 0); pthread_create(&b, 0, worker, 0); "
        "pthread_join(a, 0); pthread_join(b, 0); if (x != 2) __VERIFIER_error(); return 0; }")

CASES["store_buffering_safe"] = ("TRUE", """
int x, y, a, b;
void *first(void *p) { x = 1; a = y; return 0; }
void *second(void *p) { y = 1; b = x; return 0; }
int main(void) { pthread_t t, u; pthread_create(&t, 0, first, 0); pthread_create(&u, 0, second, 0);
pthread_join(t, 0); pthread_join(u, 0); int r = a; int s = b;
if (r == 0 && s == 0) __VERIFIER_error(); return 0; }
""")
CASES["cyclic_sources_safe"] = ("TRUE", """
int x, y;
void *first(void *p) { if (y == 1) x = 1; return 0; }
void *second(void *p) { if (x == 1) y = 1; return 0; }
int main(void) { pthread_t t, u; pthread_create(&t, 0, first, 0); pthread_create(&u, 0, second, 0);
if (x == 1) __VERIFIER_error(); return 0; }
""")
CASES["nested_join"] = ("FALSE", """
int x;
void *leaf(void *p) { x = 7; return 0; }
void *worker(void *p) { pthread_t t; pthread_create(&t, 0, leaf, 0); pthread_join(t, 0); return 0; }
int main(void) { pthread_t t; pthread_create(&t, 0, worker, 0); pthread_join(t, 0);
if (x == 7) __VERIFIER_error(); return 0; }
""")
CASES["atomic_spawn"] = ("FALSE", """
void *worker(void *p) { __VERIFIER_error(); return 0; }
int main(void) { pthread_t t; __VERIFIER_atomic_begin();
pthread_create(&t, 0, worker, 0); __VERIFIER_atomic_end(); return 0; }
""")
CASES["extern_then_definition"] = ("FALSE", """
extern int x; int x = 3;
int main(void) { if (x == 3) __VERIFIER_error(); return 0; }
""")
CASES["undefined_external_global"] = ("UNKNOWN", """
extern int x;
int main(void) { if (x == 3) __VERIFIER_error(); return 0; }
""")

for limit, expected in [(8, "TRUE"), (7, "FALSE")]:
    CASES["triangular_one_safe" if expected == "TRUE" else "triangular_one_bug"] = (expected, """
int i = 3, j = 6;
void *first(void *p) { for (int k = 0; k < 1; k++) {
  __VERIFIER_atomic_begin(); i = j + 1; __VERIFIER_atomic_end(); } return 0; }
void *second(void *p) { for (int k = 0; k < 1; k++) {
  __VERIFIER_atomic_begin(); j = i + 1; __VERIFIER_atomic_end(); } return 0; }
int main(void) { pthread_t t, u; pthread_create(&t, 0, first, 0); pthread_create(&u, 0, second, 0);
__VERIFIER_atomic_begin(); int a = i; __VERIFIER_atomic_end();
__VERIFIER_atomic_begin(); int b = j; __VERIFIER_atomic_end();
if (a > LIMIT || b > LIMIT) __VERIFIER_error(); return 0; }
""".replace("LIMIT", str(limit)))

# The middle thread combines feasible sources after joining both writers, then publishes
# two effects whose shared source choice must stay correlated when main imports them.
for bug in [False, True]:
    CASES["combined_effect_correlation_bug" if bug else "combined_effect_correlation_safe"] = (
        "FALSE" if bug else "TRUE", """
int x, y, z;
void *first(void *p) { x = 1; return 0; }
void *second(void *p) { x = 2; return 0; }
void *middle(void *p) {
  pthread_t a, b; pthread_create(&a, 0, first, 0); pthread_create(&b, 0, second, 0);
  pthread_join(a, 0); pthread_join(b, 0); int v = x; y = v; z = v; return 0;
}
int main(void) {
  pthread_t t; pthread_create(&t, 0, middle, 0); pthread_join(t, 0);
  int a = y; int b = z; if (CONDITION) __VERIFIER_error(); return 0;
}
""".replace("CONDITION", "a == 2 && b == 2" if bug else "a != b"))

CASES["atomic_private_prefix_safe"] = ("TRUE", reader_writer(
    "__VERIFIER_atomic_begin(); x = 1; int a = x; __VERIFIER_assume(a == 1); x = 2; __VERIFIER_atomic_end();",
    "int a = x; if (a == 1) __VERIFIER_error();"))
CASES["atomic_private_reads_bug"] = ("FALSE", reader_writer(
    "__VERIFIER_atomic_begin(); x = 1; int a = x; x = 2; int b = x; __VERIFIER_atomic_end(); if (a == 1 && b == 2) __VERIFIER_error();", ""))
for bug in [False, True]:
    CASES["shared_call_argument_bug" if bug else "shared_call_argument_safe"] = (
        "FALSE" if bug else "TRUE",
        "int inc(int value) { return value + 1; } " + reader_writer(
            "x = 7;", "int a = inc(x); if (CONDITION) __VERIFIER_error();").replace(
                "CONDITION", "a == 8" if bug else "a != 1 && a != 8"))

for bug in [False, True]:
    CASES["atomic_spawn_read_bug" if bug else "atomic_spawn_read_safe"] = (
        "FALSE" if bug else "TRUE", """
int x;
void *worker(void *p) { int a = x; if (a == VALUE) __VERIFIER_error(); return 0; }
int main(void) { pthread_t t; __VERIFIER_atomic_begin(); x = 1;
pthread_create(&t, 0, worker, 0); x = 2; __VERIFIER_atomic_end();
pthread_join(t, 0); return 0; }
""".replace("VALUE", "2" if bug else "1"))

# Local-source progress must leave the receiver available for later external effects.
for bug in [False, True]:
    CASES["local_then_external_bug" if bug else "local_then_external_safe"] = (
        "FALSE" if bug else "TRUE", reader_writer(
            "int delay = 0; delay = delay + 1; delay = delay + 1; delay = delay + 1; x = 2;",
            "x = 1; int a = x; if (CONDITION) __VERIFIER_error();").replace(
                "CONDITION", "a == 2" if bug else "a == 0"))
    CASES["atomic_external_before_local_bug" if bug else "atomic_external_before_local_safe"] = (
        "FALSE" if bug else "TRUE", reader_writer(
            "int delay = 0; delay = delay + 1; delay = delay + 1; x = 2;",
            "__VERIFIER_atomic_begin(); int a = x; x = 1; int b = x; "
            "__VERIFIER_atomic_end(); if (CONDITION) __VERIFIER_error();").replace(
                "CONDITION", "a == 2 && b == 1" if bug else "b != 1"))
    CASES["nested_atomic_local_bug" if bug else "nested_atomic_local_safe"] = (
        "FALSE" if bug else "TRUE", reader_writer(
            "__VERIFIER_atomic_begin(); __VERIFIER_atomic_begin(); x = 1; "
            "__VERIFIER_atomic_end(); int a = x; __VERIFIER_assume(a == 1); "
            "x = 2; __VERIFIER_atomic_end();",
            "int a = x; if (a == VALUE) __VERIFIER_error();").replace(
                "VALUE", "2" if bug else "1"))

# Instruction positions must preserve saved operands, C conversions, and SSA freshness.
for bug in [False, True]:
    CASES["instruction_operands_bug" if bug else "instruction_operands_safe"] = (
        "FALSE" if bug else "TRUE", reader_writer(
            "x = 7;", "int a = 5; int b = (a + 3) * x; "
            "if (CONDITION) __VERIFIER_error();").replace(
                "CONDITION", "b == 56" if bug else "b != 0 && b != 56"))
    CASES["instruction_arguments_bug" if bug else "instruction_arguments_safe"] = (
        "FALSE" if bug else "TRUE", "int mix(int a, int b) { return (a + 3) * b; } " + reader_writer(
            "x = 7;", "int a = 5; y = mix(a, x); int b = y; "
            "if (CONDITION) __VERIFIER_error();").replace(
                "CONDITION", "b == 56" if bug else "b != 0 && b != 56"))
    CASES["instruction_casts_bug" if bug else "instruction_casts_safe"] = (
        "FALSE" if bug else "TRUE", reader_writer(
            "x = 257;", "int a = 128; int b = (signed char)(a + 1) + (unsigned char)x; "
            "if (CONDITION) __VERIFIER_error();").replace(
                "CONDITION", "b == -126" if bug else "b != -127 && b != -126"))
    CASES["instruction_nondet_bug" if bug else "instruction_nondet_safe"] = (
        "FALSE" if bug else "TRUE", reader_writer(
            "x = 7;", "int n = __VERIFIER_nondet_int(); __VERIFIER_assume(n >= 0 && n <= 3); "
            "int b = (n + 3) * x; if (CONDITION) __VERIFIER_error();").replace(
                "CONDITION", "b == 42" if bug else "b != 0 && b != (n + 3) * 7"))
CASES["instruction_unsequenced_reads"] = ("UNKNOWN", reader_writer(
    "x = 1; y = 2;", "int a = x + y;"))

LIMIT_OPTIONS = {
    "step_cutoff": "maxSteps=2",
    "event_cutoff": "maxEvents=3",
    "state_cutoff": "maxStates=1",
    "thread_cutoff": "maxThreads=1",
}
for name in LIMIT_OPTIONS:
    CASES[name] = ("UNKNOWN", CASES["join_bug"][1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", choices=sorted(CASES))
    parser.add_argument("--cbmc", type=Path, help="Also compare supported cases with this CBMC binary")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--config", type=Path, default=ROOT / "config/symbolicThread.properties")
    parser.add_argument("--reference", action="store_true", help="Also compare with fresh solvers, full encodings, and full effect rescans")
    parser.add_argument("--option", action="append", default=[], help="Additional CPAchecker option (repeatable)")
    args = parser.parse_args()
    results = []
    with tempfile.TemporaryDirectory(prefix="symbolic-effects-") as directory:
        work = Path(directory)
        for name in args.cases or CASES:
            expected, body = CASES[name]
            source = work / (name + ".c")
            source.write_text(PRELUDE + body)
            command = [str(ROOT / "bin/cpachecker"), "--config", str(args.config.resolve()),
                       "--output-path", str(work / name), "--stats", str(source)]
            for option in args.option:
                command[1:1] = ["--option", option]
            if name == "bounded_loop":
                command[1:1] = ["--option", "cpa.symbolicThread.maxSteps=12"]
            if name in LIMIT_OPTIONS:
                command[1:1] = ["--option", "cpa.symbolicThread." + LIMIT_OPTIONS[name]]
            start = time.monotonic()
            run = subprocess.run(command, cwd=work, capture_output=True, text=True, timeout=150)
            output = run.stdout + run.stderr
            match = re.search(r"Verification result: (TRUE|FALSE|UNKNOWN)", output)
            actual = match.group(1) if match else "ERROR"
            result = {"case": name, "expected": expected, "actual": actual,
                      "seconds": round(time.monotonic() - start, 3), "exit_code": run.returncode}
            for label in ["Distinct local states", "Published effects", "Effect fixed-point rounds", "SMT feasibility checks", "Alternatives combined"]:
                metric = re.search(re.escape(label) + r":\s+(\d+)", output)
                if metric:
                    result[label] = int(metric.group(1))
            if actual != expected or (actual == "FALSE" and "Concurrent execution from SMT model:" not in output):
                print(output)
                raise AssertionError(result)
            if args.reference:
                reference_command = list(command)
                reference_command[reference_command.index("--output-path") + 1] = str(work / (name + "-reference"))
                reference_command[1:1] = ["--option", "cpa.symbolicThread.reuseSolver=false",
                                           "--option", "cpa.symbolicThread.reuseConstraints=false",
                                           "--option", "cpa.symbolicThread.reuseEffects=false"]
                reference = subprocess.run(reference_command, cwd=work, capture_output=True, text=True, timeout=150)
                reference_output = reference.stdout + reference.stderr
                match = re.search(r"Verification result: (TRUE|FALSE|UNKNOWN)", reference_output)
                result["reference"] = match.group(1) if match else "ERROR"
                if result["reference"] != actual:
                    print(reference_output)
                    raise AssertionError(result)
                if actual == "TRUE":
                    for label in ["Distinct local states", "Published effects"]:
                        metric = re.search(re.escape(label) + r":\s+(\d+)", reference_output)
                        if not metric or int(metric.group(1)) != result[label]:
                            raise AssertionError((name, "reference closure differs", label))
            if args.cbmc and name.startswith("atomic_spawn"):
                result["cbmc"] = "SKIPPED: this CBMC rejects pthread_create inside an atomic section"
            elif args.cbmc and name.startswith("nested_atomic_local"):
                result["cbmc"] = "SKIPPED: this CBMC rejects nested atomic sections"
            elif args.cbmc and expected != "UNKNOWN":
                # Use CBMC's actual pthread type/library; integer mutex stubs are CPA fixtures only.
                source.write_text("#include <pthread.h>\nvoid __VERIFIER_error(void) { __CPROVER_assert(0, \"reachability\"); }\n"
                                  "extern int __VERIFIER_nondet_int(void);\n"
                                  "extern void __VERIFIER_atomic_begin(void);\n"
                                  "extern void __VERIFIER_atomic_end(void);\n" + body.replace("pthread_mutex_t m;", "pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;"))
                cbmc = subprocess.run([str(args.cbmc), str(source), "--unwind", "8", "--unwinding-assertions",
                                       "--no-standard-checks", "--error-label", "ERROR", "--function", "main"],
                                      capture_output=True, text=True, timeout=150)
                text = cbmc.stdout + cbmc.stderr
                verdict = "FALSE" if "VERIFICATION FAILED" in text else "TRUE" if "VERIFICATION SUCCESSFUL" in text else "ERROR"
                result["cbmc"] = verdict
                if verdict != expected:
                    print(text)
                    raise AssertionError(result)
            results.append(result)
            print(json.dumps(result), flush=True)
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()

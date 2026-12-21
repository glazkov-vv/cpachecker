#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Recreate inputs from a pinned sv-benchmarks checkout without changing the checkout."""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def pair_main(first="thr1", second="thr1", init=""):
    return """int main(void) {
  %s
  pthread_t t1, t2;
  pthread_create(&t1, 0, %s, 0);
  pthread_create(&t2, 0, %s, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
""" % (init, first, second)


def adapt(name, suite, text):
    if suite == "pthread-ext":
        init = "s = __VERIFIER_nondet_int();" if name == "45_monabsex1_vs" else ""
        text = re.sub(
            r"int main\s*\([^)]*\)\s*\{[\s\S]*$",
            pair_main(second="thr2" if name == "31_simple_loop5_vs" else "thr1", init=init),
            text,
        )
    if name == "02_inc_cas":
        # Only one call site, always &value and local output &casret. Preserve atomicity.
        start = text.index("void __VERIFIER_atomic_CAS(")
        end = text.index("volatile unsigned value;", start)
        text = text[:start] + text[end:]
        text = text.replace(
            "__VERIFIER_atomic_CAS(&value,v,vn,&casret);",
            """__VERIFIER_atomic_begin();
        if (value == v) { value = vn; casret = 1; }
        else { casret = 0; }
        __VERIFIER_atomic_end();""",
        )
    if name == "03_incdec":
        text = text.replace("inc_flag = 1, value = inc_v + 1;", "inc_flag = 1; value = inc_v + 1;")
        text = text.replace("dec_flag = 1, value = dec_v - 1;", "dec_flag = 1; value = dec_v - 1;")
    if name == "28_buggy_simple_loop1_vf":
        text = "extern void __VERIFIER_assume(int);\n" + text
        text = text.replace(
            "int i, j=1, k=1;", "__VERIFIER_assume(x <= 3 && y <= 3 && z <= 3);\n  int i, j=1, k=1;"
        )
    if name in ["29_conditionals_vs", "43_NetBSD_sysmon_power_sliced"]:
        text = (
            "extern void __VERIFIER_atomic_begin(void);\nextern void __VERIFIER_atomic_end(void);\n"
            + text
        )
        for op in ["acquire", "release"]:
            text = text.replace("__VERIFIER_atomic_" + op, "component_" + op)
            pattern = r"(void component_" + op + r"\(\)\s*\{)([^}]*)(\})"
            text = re.sub(
                pattern,
                lambda m: m[1]
                + "\n  __VERIFIER_atomic_begin();"
                + m[2]
                + "  __VERIFIER_atomic_end();\n"
                + m[3],
                text,
            )
    if name == "43_NetBSD_sysmon_power_sliced":
        text = "extern void __VERIFIER_assume(int);\n" + text
        text = text.replace("while(1)", "for (int dispatch = 0; dispatch < 1; dispatch++)")
        text = text.replace(
            "for (;;) {",
            "for (int read_attempt = 0; ; read_attempt++) {\n      __VERIFIER_assume(read_attempt < 2);",
        )
        text = text.replace(
            "case 8: sysmonioctl_power(); break; }}",
            "case 8: sysmonioctl_power(); break; }\n  return 0;\n}",
        )
    if name == "31_simple_loop5_vs":
        text = text.replace("for(;;)", "for(int iteration = 0; iteration < 2; iteration++)")
        text = text.replace("while(1)", "for(int iteration = 0; iteration < 2; iteration++)")
        text = text.replace(
            "assert(a != b);",
            "int snapshot_a = a;\n    int snapshot_b = b;\n    assert(snapshot_a != snapshot_b);",
        )
    if name.startswith("stateful"):
        text = text.replace(
            "pthread_mutex_t  ma, mb;", "pthread_mutex_t ma = PTHREAD_MUTEX_INITIALIZER;"
        )
        text = re.sub(r"  pthread_mutex_init\(&m[ab], 0\);\n", "", text)
    return text


def preprocess(dest, name, text, includes):
    source = dest / (name + ".c")
    source.write_text(text)
    return subprocess.check_output(["gcc", "-E", "-P", "-m32", *includes, source.name], cwd=dest)


def guard_nvram(text):
    return text.replace(
        " *whoop_loff_t = __VERIFIER_nondet_longlong();",
        " assume_abort_if_not(whoop_loff_t != 0);\n assume_abort_if_not(whoop_buf != 0);\n"
        " *whoop_loff_t = __VERIFIER_nondet_longlong();",
    ).replace(
        " assume_abort_if_not(whoop_int >= 0);",
        " assume_abort_if_not(whoop_int >= 0);\n assume_abort_if_not(whoop_int <= 1);",
    )


def static_join(text):
    return (
        text.replace("pthread_mutex_t mutex;", "pthread_mutex_t mutex = { 0 };")
        .replace("   pthread_mutex_init(&mutex, ((void *)0));", "")
        .replace("   pthread_mutex_destroy(&mutex);", "")
        .replace("pthread_join(t1, &status);", "pthread_join(t1, 0);")
    )


def three_workers(data):
    return (
        data.replace(b"pthread_t t1, t2;", b"pthread_t t1, t2, t3;")
        .replace(
            b"  pthread_join(t1, 0);", b"  pthread_create(&t3, 0, thr1, 0);\n  pthread_join(t1, 0);"
        )
        .replace(b"  pthread_join(t2, 0);", b"  pthread_join(t2, 0);\n  pthread_join(t3, 0);")
    )


def scalar_mutex(source):
    prefix = r"""
/* Shared scalar mutex protocol used identically by both verifiers.
 * These tests use initialized, nonrecursive locks and balanced owner unlocks.
 * Critical-section bodies are not made atomic as a whole.
 */
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
extern void __VERIFIER_assume(int);
#define SCALAR_LOCK(lock) do { \
  __VERIFIER_atomic_begin(); \
  __VERIFIER_assume((lock) == 0); \
  (lock) = 1; \
  __VERIFIER_atomic_end(); \
} while (0)
#define SCALAR_UNLOCK(lock) do { \
  __VERIFIER_atomic_begin(); \
  if ((lock) != 1) { reach_error(); } \
  (lock) = 0; \
  __VERIFIER_atomic_end(); \
} while (0)

"""
    return prefix[1:] + (
        source.replace("pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;", "int m = 0;")
        .replace("pthread_mutex_lock(&m)", "SCALAR_LOCK(m)")
        .replace("pthread_mutex_unlock(&m)", "SCALAR_UNLOCK(m)")
    )


def memory_test(name):
    # Use the same error entry point and pthread declarations as the SV tasks.
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from check_shared_memory import CASES, BNB_CASES

    expected, body = (CASES | BNB_CASES)[name]
    header = """#include <assert.h>
#include <pthread.h>
extern void abort(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
void reach_error(void) { assert(0); }
"""
    return expected, header + body.replace("__VERIFIER_error();", "{reach_error(); abort();}")


def generate(sv, includes):
    dest = Path("inputs")
    dest.mkdir(exist_ok=True)
    data = {}
    tasks = json.loads(Path("tasks.json").read_text())
    for name, task in tasks.items():
        src = sv / "c" / task["source"]
        group = task["group"]
        if group == "memory":
            expected, text = memory_test(name)
            assert expected == task["expected"]
            content = preprocess(dest, name, text, includes)
        elif group == "restricted":
            content = guard_nvram(src.read_text()).encode()
        elif group == "static":
            content = static_join(src.read_text()).encode()
        elif group == "stress":
            content = three_workers(data[task["source"]])
        elif name == "29_three":
            content = three_workers(data["29_conditionals_vs"])
        elif name == "29_bug":
            content = data["29_conditionals_vs"].replace(b"  z = 1;", b"  z = 0;", 1)
        elif name == "mutant":
            content = data["03_incdec"].replace(b"value = inc_v + 1;", b"value = inc_v;")
        elif name == "03_incdec-scalar":
            text = scalar_mutex((dest / "03_incdec.c").read_text())
            content = preprocess(dest, "scalar", text, includes)
        elif group == "prepared":
            text = adapt(name, src.parent.name, src.read_text())
            content = preprocess(dest, name, text, includes)
        else:
            content = src.read_bytes()
        if hashlib.sha256(content).hexdigest() != task["sha256"]:
            raise ValueError(
                f"Input mismatch for {name}. Check the revision, gcc and libc headers."
            )
        data[name] = content
        (dest / (name + ".i")).write_bytes(content)
    print(f"Checked {len(data)} inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sv", type=Path, help="Root of sv-benchmarks")
    parser.add_argument("--include", action="append", default=[])
    args = parser.parse_args()
    generate(args.sv, args.include)

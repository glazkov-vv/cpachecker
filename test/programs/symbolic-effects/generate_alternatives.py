#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate scalar SC examples that exercise exact history combination."""
import argparse
import json
import subprocess
from pathlib import Path


def worker(name, value, count):
    writes = " ".join(f"x{i}={value};" for i in range(count))
    return f"void *{name}(void *p) {{ {writes} return 0; }}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = args.output.resolve()
    (root / "programs").mkdir(parents=True, exist_ok=True)
    cases = []
    for count in [4, 6, 8]:
        for bug in [False, True]:
            name = f"joined_{count}_" + ("bug" if bug else "safe")
            globals_ = "\n".join(f"int x{i};" for i in range(count))
            reads = " ".join(f"int a{i}=x{i};" for i in range(count))
            total = "+".join(f"a{i}" for i in range(count))
            condition = (f"sum=={2 * count}" if bug
                         else f"sum<{count} || sum>{2 * count}")
            source = (
                "#include <pthread.h>\n"
                "void __VERIFIER_error(void) { ERROR: return; }\n"
                + globals_ + "\n" + worker("first", 1, count) + "\n"
                + worker("second", 2, count) + "\n"
                + "int main(void) { pthread_t t,u; "
                "pthread_create(&t,0,first,0); pthread_create(&u,0,second,0); "
                "pthread_join(t,0); pthread_join(u,0); "
                + reads + f" int sum={total}; if ({condition}) __VERIFIER_error(); "
                "return 0; }\n")
            source_path = root / "programs" / f"{name}.c"
            input_path = root / "programs" / f"{name}.i"
            source_path.write_text(source)
            subprocess.run(["gcc", "-E", "-P", str(source_path), "-o", str(input_path)],
                           check=True)
            cases.append({
                "name": name,
                "expected": "FALSE" if bug else "TRUE",
                "source": str(source_path.relative_to(root)),
                "input": str(input_path.relative_to(root)),
                "description": (f"Two joined writers set {count} independent locations "
                                "to 1 and 2; sum checked afterwards."),
            })
    (root / "cases.json").write_text(json.dumps(cases, indent=2) + "\n")


if __name__ == "__main__":
    main()

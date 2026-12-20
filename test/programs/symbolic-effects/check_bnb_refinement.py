#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check symbolic BnB refinement against the shared-memory regression verdicts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys

from check_shared_memory import BNB_CASES, CASES as SHARED_CASES, PRELUDE, ROOT

CASES = {**SHARED_CASES, **BNB_CASES}


def check(output, name):
    expected, body = CASES[name]
    folder = output / name
    folder.mkdir(parents=True)
    source = folder / 'input.c'
    source.write_text(PRELUDE + body)
    cmd = [sys.executable, str(ROOT / 'scripts/symbolic-bnb.py'), str(source),
           '--output', str(folder), '--crosscheck']
    with (folder / 'driver.log').open('w') as stream:
        run = subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT)
    if run.returncode not in (0, 2):
        print(name, 'ERROR', folder, flush=True)
        return False
    rows = json.loads((folder / 'results.json').read_text())
    actual = rows[-1]['verdict']
    valid = actual == expected
    if name == 'alias_safe':
        valid &= any(row['memory_paths'] and row['requested'] for row in rows)
        valid &= any(row['predicates'] for row in rows)
    print(name, actual, len(rows), 'rounds', 'ok' if valid else 'FAILED', flush=True)
    return valid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('cases', nargs='*')
    args = parser.parse_args()
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda name: check(args.output.resolve(), name), args.cases or CASES))
    return 0 if all(results) else 1


if __name__ == '__main__':
    sys.exit(main())

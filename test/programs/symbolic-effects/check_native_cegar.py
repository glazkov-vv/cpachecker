#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Differential checks for symbolic CEGAR, local state reuse, and precision-file restarts."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from check_coarse_precision import INPUTS, PRELUDE, ROOT


def run(output, case, variant, options, expected):
    folder = output / case / variant
    source = output / (case + '.c')
    source.write_text(PRELUDE + INPUTS[case][1])
    cmd = [sys.executable, str(ROOT / 'scripts/symbolic-bnb.py'), str(source),
           '--output', str(folder), '--crosscheck', *options]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, text=True)
    rows = json.loads((folder / 'results.json').read_text())
    if proc.returncode != (2 if expected == 'UNKNOWN' else 0) or rows[-1]['verdict'] != expected:
        raise RuntimeError(f'{case} {variant} expected {expected}, got {proc.stdout}')
    if variant != 'external':
        log = (folder / 'cegar/run.log').read_text()
        if 'CEGAR algorithm statistics' not in log or list(folder.rglob('precision.txt')):
            raise RuntimeError(f'{case} {variant} did not run native CEGAR')
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    batch = ['--coarse-precision', 'batch']
    for case, options in [('alias_safe', []), ('joins_bug', batch),
                          ('two_paths', [*batch, '--batch-size', '1'])]:
        expected = INPUTS[case][0]
        native = run(output, case, 'reuse', options, expected)
        fresh = run(output, case, 'fresh', [*options, '--no-reuse'], expected)
        external = run(output, case, 'external', [*options, '--external'], expected)
        if case == 'alias_safe' and not any(
                row['prefix_states'] > 1 and row['reused_instructions'] for row in native):
            raise RuntimeError('No unchanged prefix or local instructions reused')
        if len(native) != len(fresh) or len(native) != len(external):
            raise RuntimeError(f'{case} pass counts differ')
        for reused, rebuilt, reference in zip(native, fresh, external):
            for key, value in rebuilt.items():
                if key != 'analysis_seconds' and reused[key] != value:
                    raise RuntimeError(f'{case} {key} changed with reuse')
            for key, value in reference.items():
                if key != 'analysis_seconds' and reused[key] != value:
                    raise RuntimeError(f'{case} {key} changed from external refinement')
        print(case, expected, len(native), 'passes agree', flush=True)
    # The first alarm refines the shared read. A later untracked copy still needs its SSA
    # definition in the second pass. Use a long block to avoid incidental CFA boundaries.
    INPUTS['after_read'] = ('TRUE', """
        int x;
        int main(void) {
          if (x != 0) __VERIFIER_error();
          int a = __VERIFIER_nondet_int();
          int b = a;
          if (b != a) __VERIFIER_error();
          return 0;
        }""")
    options = [*batch, '--batch-size', '1', '--coarse-block-size', '64']
    initial = run(output, 'after_read', 'initial', options, 'TRUE')
    persistent = run(output, 'after_read', 'persistent', [*options, '--persistent-blocks'], 'TRUE')
    if [r['rejected'] for r in initial] != [1, 1, 0] or [r['rejected'] for r in persistent] != [1, 0]:
        raise RuntimeError(f'Unexpected copy refinement: {initial} vs {persistent}')
    # With no shared reads, a forgotten local equality alone should drive refinement.
    for policy in ('core', 'minimal', 'interpolate'):
        rows = run(output, 'local_copy', policy, [*batch, '--constraint-precision', policy], 'TRUE')
        if len(rows) != 2 or not rows[0]['new_rules'] or not rows[1]['rules'] or rows[1]['tracked']:
            raise RuntimeError(f'{policy} did not refine the local data dependency alone: {rows}')
    # Exhaustion of the waitlist with pending refinement must never prove safety.
    cap = run(output, 'two_paths', 'limited', [*batch, '--rounds', '1'], 'UNKNOWN')
    if len(cap) != 1 or not cap[0]['requested']:
        raise RuntimeError('Failed to exercise refinement limit')
    # A validated error on the last allowed pass still counts.
    run(output, 'joins_bug', 'last', [*batch, '--rounds', '2'], 'FALSE')


if __name__ == '__main__':
    main()

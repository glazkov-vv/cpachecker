#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exercise incremental BnB write catalogues and verify every forward SMT query."""
import argparse
from pathlib import Path

from check_native_cegar import INPUTS, run
from check_shared_memory import BNB_CASES, CASES as MEMORY, reader_writer
from check_symbolic import CASES


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    # The first spurious candidate needs y. Only importing the worker exposes the read of x.
    INPUTS['chain'] = ('FALSE', reader_writer('y=x+1;', 'if(y==2) __VERIFIER_error();',
                                             'int x=1, y=0, unused=7;'))
    INPUTS['chain_safe'] = ('TRUE', reader_writer('y=x+1;', 'if(y==3) __VERIFIER_error();',
                                                 'int x=1, y=0, unused=7;'))
    INPUTS['indirect_source'] = ('FALSE', reader_writer(
        '*p=7;', 'if(x==7) __VERIFIER_error();', 'int x,y; int *p=&x;'))
    for name in ('same_region_latest', 'atomic_alias', 'argument_bug'):
        INPUTS[name] = BNB_CASES[name]
    for name in ('publication_safe', 'publication_bug', 'heap_bug'):
        INPUTS[name] = MEMORY[name]
    for name in ('latest_write_in_prefix', 'atomic_local_read'):
        INPUTS[name] = CASES[name]
    batch = ['--coarse-precision', 'batch', '--batch-size', '1']
    for case in ('chain', 'chain_safe', 'indirect_source', 'same_region_latest', 'atomic_alias',
                 'argument_bug', 'publication_safe', 'publication_bug', 'heap_bug',
                 'latest_write_in_prefix', 'atomic_local_read', 'joins_safe', 'joins_bug'):
        expected = INPUTS[case][0]
        for mode in ('region', 'cell'):
            rows = run(output, case, mode, [*batch, '--write-catalogue', mode], expected)
            if case.startswith('chain') and mode == 'cell':
                if [row['catalogue_keys'] for row in rows][:3] != [0, 1, 2]:
                    raise RuntimeError(f'Expected two distinct demands, got {rows}')
                fresh = run(output, case, 'fresh', [*batch, '--write-catalogue', mode, '--no-reuse'],
                            expected)
                for key in ('tracked', 'catalogue_keys', 'reached', 'rejected'):
                    if [row[key] for row in rows] != [row[key] for row in fresh]:
                        raise RuntimeError(f'{case} differs with reuse for {key}')
        print(case, expected, flush=True)
    run(output, 'chain', 'limited', [*batch, '--write-catalogue', 'cell', '--rounds', '2'], 'UNKNOWN')
    run(output, 'chain_safe', 'combined', [*batch, '--write-catalogue', 'cell',
                                         '--constraint-precision', 'interpolate'], 'TRUE')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the symbolic BnB UF analysis, using one CPAchecker CEGAR run by default."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def analyze(source, output, rounds, cpu, machine, crosscheck, max_steps, max_events,
            merge_after_lock=False, merge_publications=False, coarse_precision="off",
            batch_size=0, coarse_block_size=1, external=False, reuse=True,
            constraint_precision='off', write_catalogue='full', persistent_blocks=False):
    config = ROOT / 'config/symbolicThreadBnBRefinement.properties'
    env = os.environ.copy()
    for key in ('JDK_JAVA_OPTIONS', '_JAVA_OPTIONS', 'CPACHECKER_ARGUMENTS', 'CLASSPATH'):
        env.pop(key, None)
    previous = None
    results = []
    for index in range(rounds if external else 1):
        stage = output / (f'round-{index:02}' if external else 'cegar')
        stage.mkdir(parents=True, exist_ok=False)
        precision = stage / 'precision.txt'
        options = ['-Dsymbolic.experiment=indexed']
        if external:
            options.extend(['-Dsymbolic.pruning=predicate', f'-Dsymbolic.refinementOutput="{precision}"'])
        if previous:
            options.append(f'-Dsymbolic.precision="{previous}"')
        if crosscheck:
            options.append('-Dsymbolic.crosscheck=true')
        env['JAVA_TOOL_OPTIONS'] = ' '.join(options)
        cmd = [str(ROOT / 'bin/cpachecker'), '--config', str(config), '--stats',
               '--output-path', str(stage / 'output'), '--option', 'limits.time.cpu=' + cpu,
               '--option', 'analysis.machineModel=' + machine, str(source)]
        if external:
            cmd[1:1] = ['--option', 'analysis.algorithm.CEGAR=false']
        else:
            cmd[1:1] = ['--option', f'cegar.maxIterations={rounds - 1}']
            if not reuse:
                cmd[1:1] = ['--option', 'cpa.symbolicThread.reuseRefinedStates=false']
        for key, bound in (('maxSteps', max_steps), ('maxEvents', max_events)):
            if bound is not None:
                cmd[1:1] = ['--option', f'cpa.symbolicThread.{key}={bound}']
        if persistent_blocks:
            cmd[1:1] = ['--option', 'cpa.symbolicThread.persistentBlocks=true']
        if write_catalogue != 'full':
            cmd[1:1] = ['--option', 'cpa.symbolicThread.writeCatalogue=' + write_catalogue.upper()]
        if constraint_precision != 'off':
            cmd[1:1] = ['--option', 'cpa.symbolicThread.constraintPrecision=' + constraint_precision.upper()]
        if coarse_precision != 'off':
            cmd[1:1] = ['--option', 'cpa.symbolicThread.coarsePrecision=' + coarse_precision.upper()]
        if coarse_precision == 'batch':
            cmd[1:1] = ['--option', f'cpa.symbolicThread.batchSize={batch_size}',
                        '--option', f'cpa.symbolicThread.coarseBlockSize={coarse_block_size}']
        if merge_after_lock:
            cmd[1:1] = ['--option', 'cpa.symbolicThread.mergeAfterLock=true']
        if merge_publications:
            cmd[1:1] = ['--option', 'cpa.symbolicThread.mergePublications=true']
        log = stage / 'run.log'
        with log.open('w') as stream:
            run = subprocess.run(cmd, env=env, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
        text = log.read_text()
        match = re.search(r'^Verification result: (TRUE|FALSE|UNKNOWN)', text, re.M)
        # A CPU limit can fire while building the CFA, before a verdict is printed.
        timed_out = 'Analysis interrupted (The CPU-time limit' in text
        if not match and timed_out:
            verdict = 'UNKNOWN'
        elif run.returncode or not match:
            raise RuntimeError(f'CPAchecker failed, see {log}')
        else:
            verdict = match[1]

        def stat(label, default=0):
            found = re.search(r'^\s*' + re.escape(label) + r':\s*([\d.]+)', text, re.M)
            return type(default)(found[1]) if found else default

        if verdict == 'FALSE' and (not stat('Recovered concrete bugs')
                                   or 'Concurrent execution from SMT model:' not in text):
            raise RuntimeError(f'Missing validated witness in {log}')
        if verdict == 'TRUE' and not re.search(r'Incomplete reasons:\s*\[\]', text):
            raise RuntimeError(f'Incomplete analysis in {log}')
        if not external:
            for line in re.findall(r'^Symbolic CEGAR pass: (.*)$', text, re.M):
                row = {k: (float(v) if k == 'analysis_seconds' else int(v))
                       for k, v in (pair.split('=', 1) for pair in line.split())}
                row.update(verdict='UNKNOWN', policy=coarse_precision)
                if write_catalogue != 'full':
                    row.update(write_catalogue=write_catalogue)
                if constraint_precision != 'off':
                    row.update(constraint_precision=constraint_precision)
                if coarse_precision == 'batch':
                    row.update(batch_size=batch_size, coarse_block_size=coarse_block_size,
                               persistent_blocks=persistent_blocks)
                results.append(row)
            if not results and verdict != 'UNKNOWN':
                raise RuntimeError(f'Missing CEGAR statistics in {log}')
            if not results or (verdict == 'UNKNOWN' and 'analysis interrupted' in text.lower()):
                results.append(dict(round=len(results), verdict='UNKNOWN', interrupted=True))
            results[-1]['verdict'] = verdict
            for row in results:
                print(json.dumps(row), flush=True)
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            return verdict
        requested = stat('Requested additional sites')
        row = dict(round=index, verdict=verdict, requested=requested,
                   predicates=stat('Requested value predicates'),
                   assertion_paths=stat('Error path recoveries'),
                   memory_paths=stat('Memory error path recoveries'),
                   analysis_seconds=stat('Time for Analysis', 0.0))
        if coarse_precision != 'off':
            row.update(policy=coarse_precision, tracked=stat('Tracked CFA sites'),
                       abstract_locks=stat('Deferred mutex acquisitions'),
                       rejected=stat('Spurious error paths'),
                       reached=stat('Size of reached set'))
        if coarse_precision == 'batch':
            row.update(batch_size=batch_size, coarse_block_size=coarse_block_size,
                       persistent_blocks=persistent_blocks)
        if merge_after_lock or merge_publications:
            row.update(lock_merges=stat('Post-lock merges'),
                       publication_merges=stat('Publication merges'),
                       largest_merge=stat('Largest merged disjunction'))
        print(json.dumps(row), flush=True)
        results.append(row)
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        if verdict != 'UNKNOWN' or not requested:
            break
        if not precision.is_file() or (previous and previous.read_bytes() == precision.read_bytes()):
            raise RuntimeError(f'Missing precision growth in {log}')
        previous = precision
    return results[-1]['verdict']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--output', type=Path, required=True, help='fresh output directory')
    parser.add_argument('--rounds', type=int, default=16)
    parser.add_argument('--cpu', default='30s', help='CPU limit per CPAchecker process')
    parser.add_argument('--external', action='store_true', help='Use legacy precision-file restarts for comparison')
    parser.add_argument('--no-reuse', action='store_true', help='Recompute symbolic states after refinement')
    parser.add_argument('--machine', default='Linux64', choices=['Linux64', 'Linux32'])
    parser.add_argument('--max-steps', type=int, help='override the per-thread step bound')
    parser.add_argument('--max-events', type=int, help='override the history event bound')
    parser.add_argument('--crosscheck', action='store_true')
    parser.add_argument('--coarse-precision', choices=('off', 'frontier', 'causal', 'batch'),
                        default='off', help='Collapse initial histories and choose how to refine')
    parser.add_argument('--write-catalogue', choices=('full', 'region', 'cell'), default='full',
                        help='Restore write sources by region or cell on rejected causal traces')
    parser.add_argument('--constraint-precision', choices=('off', 'core', 'minimal', 'interpolate'),
                        default='off', help='Preserve forgotten constraints after exact UNSAT replay')
    parser.add_argument('--batch-size', type=int, default=0,
                        help='Restart after N rejected candidates if precision grew (0 = unlimited)')
    parser.add_argument('--coarse-block-size', type=int, default=1,
                        help='Project values every N completed local CFA steps in block mode')
    parser.add_argument('--persistent-blocks', action='store_true',
                        help='Keep value blocks on untracked edges after site refinement (batch only)')
    parser.add_argument('--merge-after-lock', action='store_true',
                        help='Join matching histories after mutex acquisition')
    parser.add_argument('--merge-publications', action='store_true',
                        help='Join matching write projections')
    args = parser.parse_args()
    if args.write_catalogue != 'full' and (args.external or args.coarse_precision not in ('batch', 'causal')):
        parser.error('incremental catalogues require native CEGAR with --coarse-precision batch or causal')
    if args.constraint_precision != 'off' and (args.external or args.coarse_precision not in ('batch', 'causal')):
        parser.error('constraint precision requires native CEGAR with --coarse-precision batch or causal')
    if args.external and args.no_reuse:
        parser.error('external mode always starts a fresh process')
    if args.persistent_blocks and args.coarse_precision != 'batch':
        parser.error('--persistent-blocks requires --coarse-precision batch')
    if args.batch_size < 0 or args.coarse_block_size < 1:
        parser.error('batch size must be nonnegative and coarse block size positive')
    if args.coarse_precision != 'batch' and (args.batch_size or args.coarse_block_size != 1):
        parser.error('batch size and coarse block size require --coarse-precision batch')
    if args.rounds < 1:
        parser.error('round limit must be positive')
    verdict = analyze(args.source.resolve(strict=True), args.output.resolve(), args.rounds,
                      args.cpu, args.machine, args.crosscheck, args.max_steps, args.max_events,
                      args.merge_after_lock, args.merge_publications, args.coarse_precision,
                      args.batch_size, args.coarse_block_size, args.external, not args.no_reuse,
                      args.constraint_precision, args.write_catalogue, args.persistent_blocks)
    print('Verification result:', verdict)
    return 0 if verdict != 'UNKNOWN' else 2


if __name__ == '__main__':
    sys.exit(main())

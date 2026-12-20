# Reproduce the symbolic thread comparison

The [report](../../../../doc/SymbolicThreadBenchmarks.md) and [per-run data](results.csv) use 71 input files. Each row of [tasks.json](tasks.json) pins an input by SHA-256, records the expected reachability verdict and assigns its unwinding and CPU limits. Start with a clean output directory. Input preparation writes only to the local `inputs/` directory.

## Environment

Use Linux, Python 3.10 or later, GNU time, util-linux `prlimit`, GCC and glibc headers for i386, CBMC and two built copies of CPAchecker with MathSAT available. The comparison used GCC 11.4.0, Ubuntu glibc 2.35 headers, OpenJDK 25.0.5.1 at runtime and CBMC 6.9.0 (revision `1b41bbe4ee`, binary SHA-256 `ca261555bab33303c5a8c7c327de403aeaa661ba37916a3b9eb59bc02df4d2e9`). The stock revision is the upstream CPALockator branch at `71c9c3d7d7eeecc7d723372a742ce86d01c2e594`.

Run from the root of the PR checkout. Set CBMC to the absolute path of the raw binary. The pinned checkout can be replaced by an existing copy of that revision.

```sh
NEW=$PWD
BASE="$NEW/../stock-cpalockator"
SV="$NEW/../sv-benchmarks"
CBMC=$(command -v cbmc)
git worktree add --detach "$BASE" 71c9c3d7d7eeecc7d723372a742ce86d01c2e594
git clone https://github.com/sosy-lab/sv-benchmarks.git "$SV"
git -C "$SV" checkout --detach 865e655b9dfe31b940d0ad8225fdb65f76a9b460
(cd "$BASE" && ant)
ant
cd test/programs/symbolic-effects/comparison
```

The measured host provided only the x86-64 glibc include directory. We supplied an empty `gnu/stubs-32.h` for preprocessing. No target C program is linked or run. Different system headers can change preprocessed input hashes. The preparer stops on any mismatch.

```sh
mkdir -p include/gnu
touch include/gnu/stubs-32.h
python3 prepare.py "$SV" --include=-I/usr/include/x86_64-linux-gnu --include=-I"$PWD/include"
taskset -c 0-3 python3 measure.py --modes cbmc raw cons exact cegar \
  --base "$BASE" --new "$NEW" --cbmc "$CBMC" \
  --include=-I/usr/include/x86_64-linux-gnu --include=-I"$PWD/include"
python3 summarize.py --csv fresh.csv > fresh.md
python3 summarize.py --csv fresh.csv --wall > fresh-wall.md
```

The command runs serially. For a smaller check, append `--cases 03_incdec publication_bug` to the measurement command. The summarizer expects all 355 main runs and checks the raw logs against the recorded verdicts. For each run, `runs/MODE/CASE/` contains the exact command, stdout/stderr, process usage and result. Completed cells are skipped on restart. Use a fresh `--out` after rebuilding a binary, and give each concurrent process a distinct set of cells.

## Follow-up runs

The separate [follow-up data](followup.csv) records a 180 CPU-second test of `03_incdec` and the 17 unwinding failures with a higher bound. Neither changes the main table.

```sh
python3 measure.py --modes cbmc --cbmc "$CBMC" --cpu 180 --out extended \
  --include=-I/usr/include/x86_64-linux-gnu --include=-I"$PWD/include" --cases 03_incdec
python3 measure.py --modes cbmc --cbmc "$CBMC" --unwind 64 --out retry64 \
  --include=-I/usr/include/x86_64-linux-gnu --include=-I"$PWD/include" \
  --cases $(python3 -c 'import csv; print(*(r["case"] for r in csv.DictReader(open("results.csv")) if r["verdict"]=="BOUND"))')
```

## Input provenance

* The original rows copy the checked-in SV-Benchmarks `.i` files byte for byte. The two race suites include every task with an active unreach-call verdict at the pinned revision. The camera driver and queue are additional selected cases. The six triangular tasks span loop counts of 5, 10 and 20.
* The nine `pthread-ext` templates use two workers and joins. The preparer specializes the CAS helper, separates comma assignments in `03_incdec`, limits the `28` inputs to 0 through 3, makes implicit atomic wrappers explicit in `29` and `43`, and bounds the `31` loops to two iterations with local snapshots under the mutex. The NetBSD slice selects one of nine operations per worker and limits read retries to two attempts. The stateful cases use static initialization and omit the unused mutex.
* `29_three` adds a worker. `29_bug` changes the assignment to z. `mutant` omits an increment. `03_incdec-scalar` replaces the pthread mutex with an explicit atomic scalar lock protocol. The stress cases add a third worker to `01b_inc`, `03_incdec` and `mutant`.
* The 11 memory cases reuse [project regression tests](../check_shared_memory.py), with system pthread declarations and a common reach_error assertion. They exercise sequentially consistent shared access, including deliberately unsynchronized publication. These are model tests, outside the SV-Benchmarks corpus.
* The static LDV variants replace dynamic mutex initialization with a zero-initialized static mutex, omit destruction and drop the unused join result. The restricted NVRAM copies assume non-null buffer and position allocations and restrict `whoop_int` to 0 or 1. This also restricts its use as an ioctl argument.

Expected verdicts on modified cases describe the specific generated programs. Source labels alone do not prove that a transformation preserves reachability. [prepare.py](prepare.py) contains the transformations. No modified benchmark sources or benchmark binaries need to be distributed with this PR.

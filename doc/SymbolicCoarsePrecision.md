# Coarse first passes for the symbolic BnB CPA

See the [comparison and limits](SymbolicThreadBenchmarks.md) for measurements.

The optional coarse policy reduces the number of histories that reach the CPA stop operator. It uses the existing symbolic transfer, predicate precision adjustment, thread-modular effect scheduler and error-path replay. The guard-preserving merge switches are independent and default to off.

```sh
python3 scripts/symbolic-bnb.py input.i --output /tmp/bnb-batch \
  --coarse-precision batch --machine Linux32 --crosscheck
```

CPAchecker runs all passes in one CEGAR invocation. The launcher writes `cegar/run.log` and `results.json` in the output directory. Its CPU budget covers the whole invocation. For the same refinement policy without the launcher, run

```sh
bin/cpachecker --config config/symbolicThreadBnBRefinement.properties --stats \
  --option analysis.machineModel=Linux32 --option cpa.symbolicThread.coarsePrecision=BATCH input.i
```

The Python launcher selects indexed joint SMT by default. The direct configuration uses baseline joint SMT unless you set `JAVA_TOOL_OPTIONS=-Dsymbolic.experiment=indexed`.

| Mode | Empty site precision | After a rejected error |
|---|---|---|
| OFF | Existing predicate and ordinary read abstraction | Existing site and value-predicate refinement |
| FRONTIER | Also defer mutex read sources and discard old history | Existing refinement and normal synchronization once sites are tracked |
| CAUSAL | Same initial projection | Track all CFA edges on the rejected causal trace, then restart |
| BATCH | Same initial projection | Collect edges from multiple rejected candidates before restarting |

## Tuning value abstraction and restarts in BATCH mode

| Launcher option | CPA option under `cpa.symbolicThread` | Default | Effect |
|---|---|---:|---|
| `--batch-size K` | `batchSize` | 0 | Stop the pass after K rejected candidates if the next precision has grown. Zero collects all candidates. |
| `--coarse-block-size N` | `coarseBlockSize` | 1 | Project values at eligible multiples of N local CFA steps while the site precision is empty. N must be positive. |
| `--persistent-blocks` | `persistentBlocks` | false | Keep the same schedule for untracked edges after site refinement. |

For example, to keep local relations across short branches and collect up to four rejected paths per restart, run

```sh
python3 scripts/symbolic-bnb.py input.i --output /tmp/bnb-tuned \
  --coarse-precision batch --batch-size 4 --coarse-block-size 8 --machine Linux32
```

The batch limit counts rejected error candidates, including candidates that overlap in the sites they request. If the limit is reached without any new sites, exploration continues until a restart can make progress, a real bug is found or exploration ends. The limit applies again in each pass.

The block size only changes value projection. Between boundaries the precision adjustment keeps the existing SSA constraints and skips the fresh slot copies. It still projects sources and history at the usual cuts. The step counter belongs to each thread and includes control flow, so moving a guard across a block boundary can change the number of alarms. By default, once any site is tracked, every eligible untracked edge again triggers value abstraction. A larger block can avoid a restart when a guard follows from local facts, but it can also reduce coverage or increase solver work.

### Keeping value blocks across refinements

```sh
python3 scripts/symbolic-bnb.py input.i --output /tmp/bnb-persistent \
  --coarse-precision batch --batch-size 4 --coarse-block-size 8 \
  --persistent-blocks --write-catalogue cell --machine Linux32
```

Each thread projects values at eligible CFA steps 8, 16, 24 and so on. If step 8 is tracked, precision adjustment skips that boundary. Step 9 still retains its SSA constraints. Step 16 is the next possible boundary and can forget definitions from step 8 if step 16 is untracked. A block size of 1 gives the original per-edge policy on eligible untracked edges.

The option changes only value abstraction. The CPA still creates intermediate instruction states and checks feasibility, and a published effect carries the data retained at its cut. Source selection, history projection, exact target recovery and refinement keep their existing policies. In particular, activating sites still ends the initial history abstraction. Recovering a candidate can trigger refinement even in the middle of a block.

The native regression in `check_native_cegar.py` compares the policies on a deferred global read followed by a local copy. With a long block the second pass retains the local equality and proves the assertion. Projecting after each untracked edge loses that equality and requires a third pass.

## Where states collapse

The read adapter leaves an unconstrained SSA value at an untracked ordinary read. During the initial coarse pass it does the same for the read side of a mutex acquisition, so the symbolic engine can check local ownership without branching on which unlock supplied the value. The replay trace records an outstanding source obligation. A path with an unresolved obligation cannot witness a concrete failure.

At completed cuts with no tracked sites, no ordinary or mutex read can consume a published store. The source projection removes those stores and suppresses their projections. The history projection then forgets old reads, order edges and unused events. States with the same remaining information can coincide under ordinary CPA coverage. The operators retain the continuation, bounded step, actor, handles, local locks, pending writes, atomic boundaries, allocation and spawn records. Joins and inherited atomic dependencies still use the scheduler. The replay DAG survives projection.

## What becomes precise

CAUSAL and BATCH request the CFA sites from a rejected candidate and its causal producers, including the sites of deferred reads. They learn no value predicates. A tracked edge uses the existing BnB precision policy that bypasses projection at its cut. These site choices apply to later visits to the same edge. An untracked cut may still weaken data. By default, the full store catalogue returns once any site is tracked, because another thread may now need a source. Untracked reads and mutex acquisitions can still defer their sources.

The batch policy accumulates sites only for the next CEGAR iteration. It leaves the running precision unchanged. Any rejected candidate makes the pass incomplete, even if it is the last candidate. A later validated SMT witness can still establish FALSE. Otherwise the pass returns UNKNOWN and a growing precision permits a restart. No progress leaves UNKNOWN. TRUE requires an exhausted exploration without incomplete reasons. The policy does not discard branches just because a previous pass did not visit them.

Batching can over-refine a hot region or spend time checking many related candidates. The coarse phase can also obscure value facts and raise the number of alarms. The exact BnB mode does not enable this policy.

## Incremental write catalogues

Use `--write-catalogue cell` or `--write-catalogue region` with native CAUSAL or BATCH refinement. The direct option is `cpa.symbolicThread.writeCatalogue`. The default `FULL` keeps the original behaviour. Constraint precision works independently of this choice.

```sh
python3 scripts/symbolic-bnb.py input.i --output /tmp/bnb-cells \
  --machine Linux32 --cpu 60s --coarse-precision batch --batch-size 4 \
  --coarse-block-size 8 --write-catalogue cell
```

The two incremental policies start with an empty set of active keys. A deferred read records the missing key alongside its occurrence in the recovery trace. Rejected candidates contribute keys from all causal producers to the next precision. A batch never changes the keys in use mid-pass. A tracked read still uses TOP if its key is missing, including a new alias on a previously tracked CFA edge. This avoids treating a partial source list as exhaustive.

| Policy | What a deferred read requests |
|---|---|
| REGION | Every store in the BnB region |
| CELL | The BnB region and the observed constant address. A symbolic address requests the whole region |
| Both | Mutex reads request the named mutex. Join and atomic dependencies keep their original protocol |

Every thread retains writes that can match an active key, including initial stores, writes outside the previously visited error path, and intervening writes. For a requested cell, a write to the same region is excluded only if the formula manager reduces address equality to false. The standard SMT encoding checks aliases and latest-write constraints for the retained writes. Delayed publication inside an atomic section applies to all retained writes.

An inactive write still evaluates its right-hand side and checks the address. It records the access and its fresh definitions in the recovery DAG, bypassing the forward catalogue, the SMT store constraints and publication. Event creation and ordering still run, subject to the usual history projection. Exact error validation reconstructs all omitted writes in the candidate's ancestry. The policy does not save the cost of executing those instructions or retaining their replay data.

For example, consider `x = 1` initially, a worker executing `y = x + 1` and a reader testing `y == 2`. In CELL mode the first error requests y. Resolving y in the next pass imports the worker's deferred read of x, so the third pass activates both cells and validates the bug. The regression also checks the safe variant `y == 3` and compares prefix reuse against fresh restarts.

Run `python3 test/programs/symbolic-effects/check_write_catalogue.py --output /tmp/catalogue-check` with a fresh directory. In incremental modes each pass reports `catalogue_keys` and `new_keys`. The total `requested` includes the new keys. The write counters count executed store occurrences across passes, including repeated exploration. They do not measure peak memory use.

## Refinement and reuse

1. Transfer validates a possible assertion failure or invalid memory access by replaying its causal history. A rejected candidate can request precision without creating an ARG target. `Refiner.WithPendingRefinement` exposes that request to `CEGARAlgorithm`. An actual target already has a validated witness.
2. `SymbolicThreadRefiner` installs the accumulated sites and value predicates between passes. It clears occurrence tracking, previously adjusted cuts and incomplete reasons. The CFA, compiled instructions and solver remain live. A pass that needs further refinement at the iteration limit yields UNKNOWN.
3. `SymbolicStateReuse` retains a deterministic prefix up to the first changed site, abstraction boundary, branch or communication. It wraps those states in fresh ARG nodes and queues the last one. Later, an unchanged local instruction can reuse a previous result when the full input matches and the operation preserved history. The new execution supplies the causal trace because abstract equality ignores provenance.
4. Every pass recomputes coverage, effect pairing, and pending reads. A changed producer can therefore affect a receiver in a different thread. No pass restricts exploration to the previous error path.

The per-pass statistics report `prefix_states` including the root and `reused_instructions` beyond the prefix. Set `cpa.symbolicThread.reuseRefinedStates=false` or pass `--no-reuse` to rebuild from the root while keeping solver caches. Use `--external` to reproduce the old separate processes and precision files. The external CPU limit applies to each process independently.

## Checks

Run `python3 test/programs/symbolic-effects/check_native_cegar.py --output /tmp/native-check` to compare precision growth, reached-set sizes, replay counts and verdicts with both reference modes. It also checks a refinement limit and a real error on the last allowed pass.


Run `python3 test/programs/symbolic-effects/check_coarse_precision.py --output /tmp/coarse-check` with a fresh directory. It exercises two independent spurious paths with and without a batch limit, a local copy across a block, synchronization, atomic sections, pointer and heap checks, and unsupported allocations. The test uses full SMT cross-checks. The unit tests for the adapters run with `-Dsymbolic.pruning=predicate`.

## Optional constraint precision after exact UNSAT replay

Use native CEGAR with CAUSAL or BATCH. The default `off` retains the existing site strategy.

```sh
python3 scripts/symbolic-bnb.py input.i --output /tmp/bnb-constraints \
  --machine Linux32 --cpu 60s --coarse-precision batch --batch-size 4 \
  --coarse-block-size 8 --constraint-precision interpolate
```

The corresponding CPA option is `cpa.symbolicThread.constraintPrecision`.

| Mode | Selection on a complete, UNSAT candidate |
|---|---|
| OFF | Promote the causal sites |
| CORE | Extract and check an UNSAT core of the full replay encoding. Keep the missing data clauses in that core |
| MINIMAL | Additionally delete each redundant assertion from the core before selecting missing clauses |
| INTERPOLATE | Minimize the core, then try to summarize its missing data clauses with a Craig interpolant |

Minimization is by set inclusion over the original top-level solver assertions. Removing any one remaining assertion makes this particular core satisfiable. There can be several such cores of different sizes. The procedure does not search for one of minimum cardinality. The exact replay includes the memory, ordering and reads-from constraints. Only clauses from recovered data that are absent from the candidate's data are eligible for preservation.

Let A be the conjunction of the missing core data and B the remaining core assertions. The ordinary solver verifies both `A => I` and `UNSAT(I && B)` before accepting the interpolant I. A trivial or unavailable interpolant falls back to retaining individual clauses. For example, on the adapted `03_incdec` benchmark MathSAT summarized `stored = 1` as `stored != 0`. It also summarized `tmp = read && stored = tmp + 1` as `stored = read + 1`, eliminating the local temporary.

Rules are specific to SSA occurrences and are installed with the next precision, never midway through a batch. During precision adjustment a rule keeps a summary already present, or emits it when all its premises are present. Partial matches retain just the matching clauses until they can be combined. Another branch assigning a different value to the same write symbol cannot inherit the learned equality. Projected effects use the same data as their producer. Exact recovery continues to use the original trace.

Deferred reads and conflicting fragments use ordinary site refinement. A repeated complete candidate can promote the original data clauses after an unsuccessful interpolant and then fall back to site refinement if no new rule is available. The existing restart strategy still rebuilds coverage and effect pairings. There is no dependency-based ARG invalidation.

With this option enabled the pass statistics include `rules` and `new_rules`. The `requested` count includes both new sites and rules. The totals for core sizes count assertions across queries, including repeated occurrences. For the individual cores, missing data and verified interpolants, run CPAchecker directly with `--option log.level=FINE` and inspect `CPALog.txt`.

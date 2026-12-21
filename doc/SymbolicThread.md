# Symbolic thread-modular bounded model checking

This experimental CPA checks concurrent C programs for reachable errors under sequential consistency. It gives each thread its own symbolic state and uses the existing ThreadModularCPA scheduler to exchange effects. A check can thus use a writer’s constraints without enumerating every interleaving. The main cost is reconciling the histories of communicating threads.

[Comparison with stock CPALockator and CBMC](SymbolicThreadBenchmarks.md) · [Precision and refinement options](SymbolicCoarsePrecision.md) · [Formula abstraction](FormulaAbstraction.md)

## Run a check

Build CPAchecker with Ant and use a machine model matching the input. The following commands take the same preprocessed 32-bit program. Run them from the repository root with MathSAT available.

For exact BnB memory and joint SMT checks, run

```sh
JAVA_TOOL_OPTIONS='-Dsymbolic.experiment=indexed -Dsymbolic.pruning=none' \
  bin/cpachecker --config config/symbolicThreadBnB.properties --stats \
  --option analysis.machineModel=Linux32 --option limits.time.cpu=60s input.i
```

For native refinement with incremental write catalogues, run

```sh
python3 scripts/symbolic-bnb.py input.i --output /tmp/symbolic-bnb-example \
  --machine Linux32 --cpu 60s --coarse-precision batch --batch-size 4 \
  --coarse-block-size 8 --persistent-blocks --write-catalogue cell
```

Use a fresh output directory for each invocation. The launcher writes the CPAchecker log and a JSON summary with one row per pass. The second command selects experimental tuning options explicitly. Existing predicate configurations retain their original selection of CPA and refiner.

## How a read is checked

Consider two stores to the same cell, W1 and W2, and a read R. Choosing W1 supplies its value and adds the order W1 < R. If W2 is active and aliases that cell, it must satisfy

```text
time(W2) < time(W1)  OR  time(R) < time(W2)
```

This excludes W2 between the selected write and read. Another thread can later contribute W2 through an effect, so checking only the reader’s initial prefix would miss a conflict. The composed history includes the new write and the earlier read. A shared solution must satisfy all such choices together with program order, spawn, join, mutex and atomic-section constraints. Symbolic addresses use alias conditions. A nondeterministic stored value can remain an SSA term even when the address is known.

In the refining configuration an untracked read may instead yield a fresh unconstrained value (TOP). A candidate error that still depends on a missing source needs more precision. For example, promoting a read of y can expose a writer executing `y = x + 1`. Its deferred read of x can request another refinement. The CELL option activates stores that could alias a requested cell across all threads. A symbolic address activates its region. A candidate with complete sources can still fail exact replay because its arithmetic or order constraints are infeasible.

## Where to read the implementation

The class names below are in [the symbolicthread package](../src/org/sosy_lab/cpachecker/cpa/symbolicthread/) unless linked elsewhere.

| Stage | Entry points | Responsibility |
|---|---|---|
| Configuration | `SymbolicThreadCPA`, `SymbolicThreadAlgorithm` | Select the transfer and operators, bind per-analysis precision and check completion. |
| Local execution | `SymbolicThreadTransfer`, `SymbolicThreadInstruction` | Follow CFA edges, compile expressions into smaller instructions, create SSA terms and check guards. Loops revisit CFA nodes with new local steps. |
| Communication | `SymbolicThreadModularState`, `SymbolicThreadApplyOperator` | Represent pending accesses and publications. A matching effect resumes one access and contributes the producer’s history. |
| Feasibility | `SymbolicHistory`, `SymbolicHistorySolver`, [BnBEventHeap](../src/org/sosy_lab/cpachecker/util/predicates/pathformula/pointeraliasing/BnBEventHeap.java) | Compose constraints, check ordering and reads-from choices, encode region and address dependent memory. |
| Projection | `SymbolicPredicateDomain`, `SymbolicCoarsePrecision`, `SymbolicWriteCatalogue` | Keep current value summaries or SSA blocks, control which reads and writes have precise sources and rebuild publications after projection. |
| Error checking | `SymbolicPathTrace`, `SymbolicConstraintPrecision` | Recover contributions from the local path and its producers. Validate a candidate or propose stronger precision. |
| Refinement | `SymbolicThreadRefiner`, `SymbolicStateReuse`, [CEGARAlgorithm](../src/org/sosy_lab/cpachecker/core/algorithm/CEGARAlgorithm.java) | Install pending precision, reuse eligible prefixes, and recompute coverage and pairings. Only refiners implementing `Refiner.WithPendingRefinement` use the new CEGAR hook. |

## Interpreting a result

* TRUE requires exhausted exploration with no incomplete reason. A successful result on a restricted harness applies only to that harness.
* FALSE requires a feasible error history. The refining mode checks candidates by exact replay. Check the concurrent execution in the log.
* UNKNOWN can indicate unsupported syntax or memory, unresolved candidates, refinement limits or exhausted exploration budgets. A killed process may emit no final verdict.

The defaults bound each local execution to 128 steps and a composed history to 512 events, with 8 threads and a 20,000-state limit. A block size of eight schedules value abstraction at multiples of eight completed local steps and skips ineligible boundaries. It neither groups eight instructions into one state nor bounds a loop to eight iterations.

The supported subset includes scalar operations, direct pthread operations, statically initialized mutexes, explicit atomic sections, selected pointer and field accesses and pre-spawn allocations. Dynamic mutex initialization, arbitrary aggregate layouts, general pointer arithmetic and allocation after thread creation remain limitations. The comparison records failures on actual drivers. The encoding targets sequentially consistent bounded execution and makes no claim of full C or weak-memory support.

## Regression checks

```sh
python3 test/programs/symbolic-effects/check_native_cegar.py --output /tmp/native-check
python3 test/programs/symbolic-effects/check_write_catalogue.py --output /tmp/catalogue-check
```

These checks compare fresh and reused refinement, external restarts, bounded refinement, and incremental write selection. See [the measurement instructions](../test/programs/symbolic-effects/comparison/README.md) to reproduce the larger comparison.

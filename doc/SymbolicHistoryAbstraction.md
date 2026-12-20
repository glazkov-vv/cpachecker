# Precision-directed history abstraction (optional)

Enable with the existing predicate-value mode:

```sh
JAVA_TOOL_OPTIONS='-Dsymbolic.experiment=graph-boundary -Dsymbolic.pruning=predicate -Dsymbolic.projectValueQueries=true -Dsymbolic.historyAbstraction=precision' \
  bin/cpachecker --config config/symbolicThreadModular.properties --stats program.c
```

`symbolic.historyAbstraction=none` is the default. Unknown mode names and enabling history
abstraction without predicate mode are rejected. Guarded alternatives remain unsupported by
this error-path-refinement prototype, as before.

## What the switch does

After a completed symbolic step, the CPA precision adjustment first abstracts values and then
projects the **operational history**. Subsequent transfer, apply, equality and implication
coverage all see that projected state. This is not a comparator that ignores history while
successor computation continues to consult it.

The site precision already stored in the experiment's precision file requests event
occurrences. In precision mode:

* A past read and its reads-from choice survive only if its site is requested.
* An explicit order edge survives only when both endpoint occurrences are requested.
* Other past event records are removed unless requested or needed by the live interface.
* Selected control-step identities remain, using the existing site-precision machinery.

The live interface still includes **all available write sources**, the last event,
unpublished writes, atomic-stack endpoints and synchronization records. Local values,
locks, handles, call stack, current control location, actor identities and unfolding bounds
are retained. The generic formula module is unchanged architecturally: it has no history
or thread dependency.

This means states differing only in forgotten read-source/order/control constraints can now
be covered, including by ordinary equality when the projected states become identical.
States with different available write sources, synchronization capabilities or unfolding
positions are still distinguished. This is not yet a current-values-only finite abstraction
of concurrent execution. In particular, historical write payloads remain in the value
interface while the current effect protocol can select them.

## Soundness and refinement

The projection removes constraints, retains every possible local source, and preserves the
records consulted by future publication/synchronization operations. It introduces possible
executions; it does not delete possible sources. Removing the write catalogue or merely
omitting it from equality would need a different abstract interference summary.

Numeric abstraction is computed before forgetting reads, so currently requested predicates
can use the read-value equality. Dropping that read afterwards also drops its temporal/RF
constraint from future checks. Exact read choices, ordering, and SSA definitions remain only
in the existing causal derivation metadata, which does not participate in state equality.
Projection preserves that metadata without constructing an accumulated exact state.

At a candidate error, the existing validator reconstructs its causal ancestry, including
producer threads. An infeasible candidate in history mode requests the CFA sites from that
error ancestry, even if the recovered history is structurally compatible and only its exact
formula is unsatisfiable. Re-exploration with those sites retains the relevant history.
The current refiner requests the whole rejected path's site set, not a minimal temporal core.
It can be coarse and may lose much of the initial state reduction. No whole-program exact
fallback is introduced. If refinement or resource limits prevent completion, return UNKNOWN.

The standard equality/implication coverage relation is unchanged: it compares actual projected
states. Publications are rebuilt with their owner's projected history in the same precision
adjustment. Exact reconstruction remains restricted to candidate errors.

## One-step execution and incidental optimizations

Ordinary execution already extended the current **abstract** state by one symbolic step; it
was not repeatedly recovering the complete exact path. Its cost came from how much active
history that abstract state retained, plus formula/solver processing at the next cut.

Function/type declaration transitions perform no symbolic execution and now skip value
abstraction. The generic formula module also avoids introducing aliases for an already
canonical identity interface and avoids a separate SAT query before nonempty Boolean all-SAT
(the all-SAT result itself represents bottom for unsatisfiable input). These are independent
optimizations, active with history mode both enabled and disabled.

## Validation

`SymbolicHistoryAbstractionTest` checks operational projection, newly possible coverage,
requested-history discrimination, preservation of read sources and synchronization records,
weakening of the exact encoding, unchanged causal recovery, permissive effect application
with exact rejection of an incompatible ancestry, consistent publication rebuilding, and
history refinement on structurally valid spurious errors.

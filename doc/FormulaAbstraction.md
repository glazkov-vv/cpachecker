# Independent formula abstraction and CPA operators

The symbolic C/SSA encoder remains responsible for transitions. Abstraction is a separate,
reusable formula service and a set of CPA operators. Neither layer imports symbolic-thread
states, histories, effects, CFA nodes, nor the native PredicateCPA implementation.

## Formula service

`util/predicates/abstraction/FormulaAbstraction` takes a solver, a region manager (normally
BDD), and a shutdown notifier. Its input is:

* A Boolean formula F.
* A map from canonical output variables to their current terms in F.
* A finite set P of predicates over the canonical output variables.
* A mode: PROJECT, CARTESIAN, or BOOLEAN.

For example, `F = (x0 = 0 AND x1 = x0 + 1)` with interface `{x -> x1}`:

```java
var projected = abstraction.projectCurrent(F, Map.of(x, x1));
// projected.formula(): x = 1; old SSA variables have disappeared.
var summary = abstraction.abstractFormula(F, Map.of(x, x1), predicates, Mode.BOOLEAN);
```

The caller chooses which values are current; the service knows no variable naming scheme.
An output name may also occur as an old input name: fresh temporary output bindings prevent
capture. Several output variables may refer to the same input term, preserving aliasing.
Current terms may be constants or expressions. All formulas must belong to the same solver
context. Instances and injected region managers are intended for one analysis thread.

PROJECT repeatedly substitutes solvable hidden equality definitions, then drops whole
remaining conjuncts containing hidden variables. It never removes just a disjunct.
This is a sound overapproximation of existential projection, not general quantifier
elimination. The result reports eliminated definitions and dropped conjuncts. When no
conjunct was dropped, the projection is exact. Solving an SSA chain can retain relations
between current values even though their old definitions disappear. Unsolved arithmetic
constraints can be lost; the operator makes no claim to complete arithmetic elimination.

CARTESIAN returns the conjunction of all P literals entailed by the original input.
BOOLEAN enumerates satisfiable valuations of P with SMT all-SAT, constructs a BDD, and
returns its formula. It preserves correlations such as `p OR q` when neither p nor q is
individually entailed. This is the strongest Boolean abstraction over the supplied finite
predicate basis. Neither mode queries the lossy PROJECT result: hidden input variables
remain existential in the SAT queries after exact definition substitution. Empty precision
returns TRUE for satisfiable input and FALSE for unsatisfiable input. Results mention only
canonical interface variables and are cached with formula, interface, predicates, and mode.

## CPA operators

`core/defaults/formula` contains:

* `FormulaPrecision`: immutable mode and predicates, with `addPredicates` for refinement.
* `FormulaPrecisionAdjustment`: the host adapter selects abstraction points, supplies the
  formula/interface/precision, and rebuilds the host state from the summary. FALSE removes
  the successor. Non-abstraction points pass through. A following precision adjustment can
  preserve independent policies such as breaking at a validated target.
* `FormulaAbstractDomain`: implication coverage for canonical formula components when their
  host contexts agree. `stopOperator()` supplies standard StopSep. Components are checked
  independently, so facts from a local state cannot justify coverage of a separately
  consumable effect. The context must include all non-formula information relevant to future
  transitions, and component positions must have the same meaning in both states.

Merge remains SEP: the generic layer cannot decide how arbitrary host metadata or execution
provenance should be joined. Refinement policy is outside the module. Adding predicates to an
already weakened state cannot recover lost facts; the owner must re-explore affected paths.

## Symbolic-thread adapter

`SymbolicPredicateDomain` now supplies the program-specific interface and trace bookkeeping.
It delegates abstraction and implication to the generic module; it no longer constructs a
PredicateAbstractionManager or PathFormulaManager. The adapter exposes live locals/return,
latest own memory observations, and write payloads that can still feed future reads. Historical
writes are part of this adapter's live interface, not a requirement of the generic service.

In ThreadModularCPA mode, `SymbolicThreadCPA.getPrecisionAdjustment()` installs the generic
operator. It abstracts completed RUN and EMIT states. Every EMIT publication is rebuilt with
its owner's abstracted history before it is projected as an effect. Pending reads and partial
instructions are left to transfer/apply. EMIT-to-RUN administrative transitions reuse the
existing summary at the same precision. A changed precision is applied again.

The optional legacy standalone scheduler still invokes the adapter from transfer because it
publishes internally. The thread-modular path no longer abstracts in transfer. Other pruning
experiments are unchanged. Transfer's diagnostic state/effect counters and resource-limit
registration still see generated states before precision adjustment; they are not reached-set
counts after abstraction.

Exact reconstruction is still only at candidate errors and includes their contributing
producer histories. Derived summaries are not recorded as exact trace constraints. The
[native refiner](SymbolicCoarsePrecision.md) installs the next precision between passes.

## Optional history abstraction

The symbolic adapter can additionally project unrequested operational history at the same
precision-adjustment boundary. See [SymbolicHistoryAbstraction.md](SymbolicHistoryAbstraction.md).
The general formula module and CPA operators remain independent of that representation.

## Validation

`FormulaAbstractionTest` exercises SSA elimination, live relations, conservative disjunction
forgetting, name capture, aliases, expression/constant interfaces, bitvector wrap, Cartesian
versus Boolean precision, hidden-variable implications, bottom, validation, and caching.
`FormulaOperatorsTest` uses a tiny independent host state to test precision adjustment,
bottom, break policy, context-sensitive stop, independent components, and immutable precision.
`SymbolicPredicateDomainTest` also checks consistent publication abstraction, exact trace
recovery, administrative reuse, and changed precision.

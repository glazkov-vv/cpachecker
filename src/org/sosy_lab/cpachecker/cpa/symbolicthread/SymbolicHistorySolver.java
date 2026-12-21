// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.cpachecker.util.predicates.smt.Solver;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.ProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;

/** Exact SC compatibility for concrete reads-from choices over scalar, indivisible locations. */
final class SymbolicHistorySolver implements AutoCloseable {
  private final Solver solver;
  private final FormulaManagerView fmgr;
  private final boolean numericForward =
      System.getProperty("symbolic.forwardChecks", "history").equals("data");
  private final Map<BooleanFormula, Boolean> numericCache = new HashMap<>();
  private long numericForwardChecks;
  private final boolean projectValueQueries = Boolean.getBoolean("symbolic.projectValueQueries");
  private final Map<BooleanFormula, Boolean> projectedValueCache = new HashMap<>();
  private long projectedValueQueries, projectedValueCacheHits;
  private final Map<SymbolicHistory, Boolean> cache = new HashMap<>();
  private final SymbolicHistoryConstraints incrementalConstraints;
  private final boolean reuseSolver;
  private final boolean reuseConstraints;
  private final boolean reuseCores;
  private final int resetAfter;
  private final @Nullable SymbolicPrefixProver prefixProver;
  private final Map<BooleanFormula, BooleanFormula> activations = new LinkedHashMap<>();
  private final List<Set<BooleanFormula>> cores = new ArrayList<>();
  private @Nullable ProverEnvironment persistentProver;
  private long activationId;
  private long solverCalls;
  private long coreHits;
  private long resets;
  private long guardsAdded;
  private long fullConstraintsGenerated;
  private long buildNanos;
  private long solveNanos;
  private long checks;
  private long cacheHits;
  private long rejected;
  private final String experiment = System.getProperty("symbolic.experiment", "baseline");
  private final boolean crosscheck = Boolean.getBoolean("symbolic.crosscheck");
  private final boolean lazy = experiment.startsWith("lazy");
  private final boolean memo = experiment.equals("lazy-memo");

  private record Latest(String source, String competitor, String location) {}

  private final Map<String, Set<Latest>> learnedLatest = new HashMap<>();
  private long reusedLatest;
  private long graphChecks, graphRejected, graphFallbacks, graphDecisions, graphNanos;
  private long graphNodes, graphMemoryChoices, graphAtomicChoices, graphBoundaries;
  private final Map<org.sosy_lab.java_smt.api.Formula, Boolean> orderIndependent = new HashMap<>();

  private boolean orderIndependent(org.sosy_lab.java_smt.api.Formula formula) {
    return orderIndependent.computeIfAbsent(
        formula,
        f ->
            fmgr.extractVariableNames(f).stream()
                .noneMatch(
                    name -> name.startsWith("stm.clock.") || name.startsWith("stm.rfclock.")));
  }

  private final boolean dropData = experiment.equals("drop-data");
  private boolean refined;
  private long lazyModels, lazyLemmas, modelNanos, activeConstraints;
  private long exactTargetChecks, spuriousTargets, droppedData;

  boolean validateTarget(SymbolicHistory history) throws SolverException, InterruptedException {
    if (!dropData || refined) {
      return true;
    }
    exactTargetChecks++;
    if (!solver.isUnsat(formula(history))) {
      return true;
    }
    // Coarse refinement: all subsequent queries use the exact encoding.
    // Histories/provenance were never discarded and coverage remains exact equality.
    refined = true;
    cache.clear();
    spuriousTargets++;
    return false;
  }

  boolean validateRecoveredPath(SymbolicHistory history)
      throws SolverException, InterruptedException {
    exactTargetChecks++;
    return !solver.isUnsat(formula(history));
  }

  long checks() {
    return checks;
  }

  long cacheHits() {
    return cacheHits;
  }

  long rejected() {
    return rejected;
  }

  SymbolicHistorySolver(Solver pSolver) {
    this(pSolver, true, true, true, 50000, false);
  }

  SymbolicHistorySolver(
      Solver pSolver,
      boolean pReuseSolver,
      boolean pReuseConstraints,
      boolean pReuseCores,
      int pResetAfter,
      boolean usePrefixSolver) {
    if (numericForward && !SymbolicStatePruning.PREDICATE) {
      throw new IllegalArgumentException(
          "Numeric-only forward checks require predicate error validation");
    }
    solver = pSolver;
    fmgr = solver.getFormulaManager();
    reuseSolver = pReuseSolver;
    reuseConstraints = pReuseConstraints;
    reuseCores = pReuseCores;
    resetAfter = pResetAfter;
    // Lazy checking reads models from the activation prover. Leave that protocol unchanged.
    prefixProver =
        usePrefixSolver && reuseSolver && !lazy
            ? new SymbolicPrefixProver(solver, reuseCores, resetAfter)
            : null;
    incrementalConstraints = new SymbolicHistoryConstraints(fmgr, lazy);
  }

  private IntegerFormula clock(String id) {
    return fmgr.getIntegerFormulaManager().makeVariable("stm.clock." + id);
  }

  private BooleanFormula before(String first, String second) {
    return fmgr.getIntegerFormulaManager().lessThan(clock(first), clock(second));
  }

  BooleanFormula formula(SymbolicHistory history) {
    return fmgr.getBooleanFormulaManager().and(fullConstraints(history));
  }

  List<BooleanFormula> fullConstraints(SymbolicHistory history) {
    var b = fmgr.getBooleanFormulaManager();
    List<BooleanFormula> constraints = new ArrayList<>(history.data());
    var integers = fmgr.getIntegerFormulaManager();
    for (String event : history.events().keySet()) {
      constraints.add(integers.greaterOrEquals(clock(event), integers.makeNumber(0)));
    }
    for (var edge : history.order()) {
      constraints.add(before(edge.before(), edge.after()));
    }
    // Distinct writes to one location must have one common serialization order.
    List<SymbolicHistory.Access> writes = new ArrayList<>(history.writes().values());
    for (int i = 0; i < writes.size(); i++) {
      var w = writes.get(i);
      if (w.address() != null) {
        constraints.add(SymbolicReadEncoding.store(fmgr, w));
      }
      for (int j = i + 1; j < writes.size(); j++) {
        var u = writes.get(j);
        if (w.location().equals(u.location())) {
          constraints.add(SymbolicReadEncoding.serialization(fmgr, w, u));
        }
      }
    }
    for (var read : history.reads().values()) {
      constraints.addAll(SymbolicReadEncoding.sourceConstraints(fmgr, history, read));
      for (var write : writes) {
        constraints.addAll(
            SymbolicReadEncoding.competing(fmgr, history.alternatives(), read, write));
      }
    }
    for (var section : history.atomicEnds().entrySet()) {
      String begin = section.getKey();
      String end = section.getValue();
      String actor = history.events().get(begin).actor();
      for (var event : history.events().values()) {
        if (!event.actor().equals(actor)) {
          constraints.add(
              end.isEmpty()
                  ? before(event.id(), begin)
                  : b.or(before(event.id(), begin), before(end, event.id())));
        }
      }
    }
    return constraints;
  }

  boolean feasible(SymbolicHistory history) throws SolverException, InterruptedException {
    return feasible(history, SymbolicHistory.empty());
  }

  boolean feasible(SymbolicHistory history, SymbolicHistory predecessor)
      throws SolverException, InterruptedException {
    if (numericForward) {
      return numericallyFeasible(history);
    }
    Boolean old = cache.get(history);
    if (old != null) {
      cacheHits++;
      return old;
    }
    checks++;
    long start = System.nanoTime();
    Set<BooleanFormula> constraints;
    boolean graphEligible =
        (experiment.equals("graph") || experiment.equals("graph-boundary"))
            && !history.alternatives()
            && history.data().stream().allMatch(this::orderIndependent)
            && history.writes().values().stream()
                .allMatch(w -> w.address() == null && orderIndependent(w.value()))
            && history.reads().values().stream()
                .allMatch(r -> orderIndependent(r.access().value()));
    try {
      if (graphEligible && projectValueQueries) {
        constraints = Set.of(projectedValueFormula(history));
      } else if (graphEligible) {
        // With fixed sources and unconditional events, value and order formulas are independent.
        constraints = new LinkedHashSet<>(history.data());
        for (var read : history.reads().values()) {
          var write = history.writes().get(read.source());
          if (write == null || !write.location().equals(read.access().location())) {
            throw new IllegalArgumentException("Read without source write");
          }
          constraints.add(fmgr.makeEqual(write.value(), read.access().value()));
        }
      } else if (reuseConstraints) {
        constraints =
            prefixProver != null && !dropData
                ? incrementalConstraints.view(history, predecessor)
                : incrementalConstraints.constraints(history, predecessor);
      } else {
        var full = fullConstraints(history);
        fullConstraintsGenerated += full.size();
        constraints = new LinkedHashSet<>(full);
      }
    } finally {
      buildNanos += System.nanoTime() - start;
    }
    if (dropData && !refined) {
      constraints = new LinkedHashSet<>(constraints);
      int before = constraints.size();
      constraints.removeAll(history.data());
      droppedData += before - constraints.size();
    }
    activeConstraints += constraints.size();
    boolean result;
    start = System.nanoTime();
    try {
      if (graphEligible) {
        graphChecks++;
        long graphStart = System.nanoTime();
        var order =
            experiment.equals("graph-boundary")
                ? SymbolicOrderGraph.checkBoundaries(history)
                : SymbolicOrderGraph.check(history);
        graphNanos += System.nanoTime() - graphStart;
        graphDecisions += order.decisions();
        graphNodes += order.nodes();
        graphMemoryChoices += order.memoryChoices();
        graphAtomicChoices += order.atomicChoices();
        graphBoundaries += order.boundaries();
        if (order.satisfiable() == null) {
          graphFallbacks++;
          result = feasibleIncrementally(new LinkedHashSet<>(fullConstraints(history)));
        } else if (!order.satisfiable()) {
          graphRejected++;
          result = false;
        } else {
          result =
              projectValueQueries
                  ? checkProjectedValues(constraints.iterator().next())
                  : feasibleIncrementally(constraints);
        }
      } else if (lazy && reuseConstraints) {
        result = feasibleLazily(history, constraints);
      } else if (reuseSolver) {
        result = feasibleIncrementally(constraints, prefixProver);
      } else {
        solverCalls++;
        result = !solver.isUnsat(fmgr.getBooleanFormulaManager().and(constraints));
      }
    } finally {
      solveNanos += System.nanoTime() - start;
    }
    if (crosscheck) {
      boolean exact = !solver.isUnsat(formula(history));
      if ((!dropData || refined) ? result != exact : (!result && exact)) {
        throw new IllegalStateException("Experimental encoding disagrees with full encoding");
      }
    }
    cache.put(history, result);
    if (!result) {
      rejected++;
    }
    return result;
  }

  /** Exact existential elimination of fresh read aliases, then alpha-renaming for SAT reuse. */
  BooleanFormula projectedValueFormula(SymbolicHistory history) throws InterruptedException {
    var b = fmgr.getBooleanFormulaManager();
    Map<org.sosy_lab.java_smt.api.Formula, org.sosy_lab.java_smt.api.Formula> bindings =
        new LinkedHashMap<>();
    List<BooleanFormula> complete = new ArrayList<>(history.data());
    boolean eliminate = true;
    for (var read : history.reads().values()) {
      var source = history.writes().get(read.source());
      if (source == null || !source.location().equals(read.access().location())) {
        throw new IllegalArgumentException("Read without matching source write");
      }
      var lhs = read.access().value();
      var rhs = source.value();
      complete.add(fmgr.makeEqual(lhs, rhs));
      var old = bindings.putIfAbsent(lhs, rhs);
      if (!fmgr.extractVariables(lhs).containsValue(lhs) || (old != null && !old.equals(rhs))) {
        eliminate = false;
      }
    }
    // Normalized writes use distinct payload variables. General expressions or cyclic alias
    // systems can fall back to the original equalities instead of making an unsafe substitution.
    Set<org.sosy_lab.java_smt.api.Formula> readers = bindings.keySet();
    for (var rhs : bindings.values()) {
      if (!java.util.Collections.disjoint(fmgr.extractVariables(rhs).values(), readers)) {
        eliminate = false;
      }
    }
    BooleanFormula value =
        eliminate ? fmgr.substitute(b.and(history.data()), bindings) : b.and(complete);
    Map<org.sosy_lab.java_smt.api.Formula, org.sosy_lab.java_smt.api.Formula> names =
        new LinkedHashMap<>();
    new java.util.TreeMap<>(fmgr.extractVariables(value))
        .forEach(
            (name, term) -> {
              String type =
                  java.util.Base64.getUrlEncoder()
                      .withoutPadding()
                      .encodeToString(
                          fmgr.getFormulaType(term)
                              .toString()
                              .getBytes(java.nio.charset.StandardCharsets.UTF_8));
              names.put(
                  term,
                  fmgr.makeVariable(
                      fmgr.getFormulaType(term), "stm.valuequery." + names.size() + "." + type));
            });
    return fmgr.simplify(fmgr.substitute(value, names));
  }

  private boolean checkProjectedValues(BooleanFormula formula)
      throws SolverException, InterruptedException {
    projectedValueQueries++;
    Boolean old = projectedValueCache.get(formula);
    if (old != null) {
      projectedValueCacheHits++;
      return old;
    }
    boolean result = feasibleIncrementally(Set.of(formula));
    if (projectedValueCache.size() >= 4096) {
      projectedValueCache.clear();
    }
    projectedValueCache.put(formula, result);
    return result;
  }

  /** Diagnostic coarsening: keep our value/RF encoding, postpone temporal constraints to errors. */
  private boolean numericallyFeasible(SymbolicHistory history)
      throws SolverException, InterruptedException {
    if (history.alternatives()) {
      throw new IllegalArgumentException("Numeric experiment requires fixed read sources");
    }
    numericForwardChecks++;
    long start = System.nanoTime();
    Set<BooleanFormula> constraints = new LinkedHashSet<>(history.data());
    for (var read : history.reads().values()) {
      var source = history.writes().get(read.source());
      if (source == null) {
        throw new IllegalArgumentException("Read without source write");
      }
      constraints.add(fmgr.makeEqual(read.access().value(), source.value()));
    }
    BooleanFormula formula = fmgr.getBooleanFormulaManager().and(constraints);
    buildNanos += System.nanoTime() - start;
    Boolean old = numericCache.get(formula);
    if (old != null) {
      cacheHits++;
      return old;
    }
    checks++;
    solverCalls++;
    start = System.nanoTime();
    boolean result;
    try {
      result = !solver.isUnsat(formula);
    } finally {
      solveNanos += System.nanoTime() - start;
    }
    numericCache.put(formula, result);
    if (!result) {
      rejected++;
    }
    return result;
  }

  private boolean feasibleIncrementally(Set<BooleanFormula> constraints)
      throws SolverException, InterruptedException {
    return feasibleIncrementally(constraints, null);
  }

  private boolean feasibleIncrementally(
      Set<BooleanFormula> constraints, @Nullable SymbolicPrefixProver prefix)
      throws SolverException, InterruptedException {
    for (var core : cores) {
      if (constraints.containsAll(core)) {
        coreHits++;
        return false;
      }
    }
    if (prefix != null) {
      solverCalls++;
      if (!prefix.isUnsat(constraints)) {
        return true;
      }
      if (reuseCores) {
        var core = prefix.core();
        if (!core.isEmpty() && constraints.containsAll(core)) {
          rememberCore(core);
        }
      }
      return false;
    }
    if (persistentProver != null && activations.size() >= resetAfter) {
      persistentProver.close();
      persistentProver = null;
      activations.clear();
      resets++;
    }
    if (persistentProver == null) {
      persistentProver =
          lazy
              ? solver.newProverEnvironment(ProverOptions.GENERATE_MODELS)
              : reuseCores
                  ? solver.newProverEnvironment(ProverOptions.GENERATE_UNSAT_CORE_OVER_ASSUMPTIONS)
                  : solver.newProverEnvironment();
    }
    var b = fmgr.getBooleanFormulaManager();
    Map<BooleanFormula, BooleanFormula> selected = new LinkedHashMap<>();
    for (var constraint : constraints) {
      BooleanFormula activation = activations.get(constraint);
      if (activation == null) {
        activation = b.makeVariable("stm.activation." + activationId++);
        persistentProver.addConstraint(b.implication(activation, constraint));
        activations.put(constraint, activation);
        guardsAdded++;
      }
      selected.put(activation, constraint);
    }
    solverCalls++;
    if (!reuseCores || lazy) {
      return !persistentProver.isUnsatWithAssumptions(selected.keySet());
    }
    // This API performs the check and returns a core iff UNSAT; no second solve is needed.
    var core = persistentProver.unsatCoreOverAssumptions(selected.keySet());
    if (core.isPresent()) {
      Set<BooleanFormula> explanation = new LinkedHashSet<>();
      for (var assumption : core.orElseThrow()) {
        var constraint = selected.get(assumption);
        if (constraint == null) {
          throw new IllegalStateException("Solver core contains an unselected activation");
        }
        explanation.add(constraint);
      }
      rememberCore(explanation);
      return false;
    }
    return true;
  }

  // Store constraints so cores remain valid across prover resets.
  private void rememberCore(Set<BooleanFormula> explanation) {
    if (cores.size() == 256) {
      cores.remove(0);
    }
    cores.add(Set.copyOf(explanation));
  }

  private boolean feasibleLazily(SymbolicHistory history, Set<BooleanFormula> base)
      throws SolverException, InterruptedException {
    Set<BooleanFormula> active = new LinkedHashSet<>(base);
    Map<String, List<SymbolicHistory.Access>> byLocation = new LinkedHashMap<>();
    for (var write : history.writes().values()) {
      byLocation.computeIfAbsent(write.location(), unused -> new ArrayList<>()).add(write);
    }
    if (memo) {
      for (var read : history.reads().values()) {
        for (var lemma : learnedLatest.getOrDefault(read.access().event(), Set.of())) {
          var competitor = history.writes().get(lemma.competitor());
          var source = history.writes().get(lemma.source());
          if (read.sources().contains(lemma.source())
              && competitor != null
              && source != null
              && read.access().location().equals(lemma.location())
              && competitor.location().equals(lemma.location())
              && source.location().equals(lemma.location())) {
            active.add(latestClause(history, read, lemma.source(), lemma.competitor()));
            reusedLatest++;
          }
        }
      }
    }
    // Lemmas are guarded and activated only for histories containing their interactions.
    while (true) {
      if (!feasibleIncrementally(active)) {
        return false;
      }
      if (memo && history.reads().isEmpty()) {
        return true;
      }
      lazyModels++;
      long start = System.nanoTime();
      Set<BooleanFormula> violated = new LinkedHashSet<>();
      try (var model = persistentProver.getModel()) {
        Map<String, BigInteger> clocks = new HashMap<>();
        if (memo) {
          for (String id : history.writes().keySet()) {
            clocks.put(id, model.evaluate(clock(id)));
          }
          for (String id : history.reads().keySet()) {
            clocks.put(id, model.evaluate(clock(id)));
          }
        } else {
          for (String id : history.events().keySet()) {
            clocks.put(id, model.evaluate(clock(id)));
          }
        }
        for (var read : history.reads().values()) {
          String source = null;
          for (String candidate : read.sources()) {
            if (!history.alternatives()
                || Boolean.TRUE.equals(
                    model.evaluate(SymbolicReadEncoding.selected(fmgr, read, candidate)))) {
              source = candidate;
              break;
            }
          }
          if (source == null) {
            throw new IllegalStateException("No selected source in model");
          }
          BigInteger w = clocks.get(source);
          BigInteger r = clocks.get(read.access().event());
          for (var other : byLocation.getOrDefault(read.access().location(), List.of())) {
            if (other.event().equals(source) || other.event().equals(read.access().event())) {
              continue;
            }
            BigInteger u = clocks.get(other.event());
            if (u.compareTo(w) >= 0 && u.compareTo(r) <= 0) {
              violated.add(latestClause(history, read, source, other.event()));
              if (memo) {
                learnedLatest
                    .computeIfAbsent(read.access().event(), unused -> new LinkedHashSet<>())
                    .add(new Latest(source, other.event(), read.access().location()));
              }
            }
          }
        }
      } finally {
        modelNanos += System.nanoTime() - start;
      }
      if (violated.isEmpty()) {
        return true;
      }
      int size = active.size();
      active.addAll(violated);
      lazyLemmas += active.size() - size;
      if (active.size() == size) {
        throw new IllegalStateException("Lazy consistency made no progress");
      }
    }
  }

  private BooleanFormula latestClause(
      SymbolicHistory history, SymbolicHistory.Read read, String source, String competitor) {
    var b = fmgr.getBooleanFormulaManager();
    BooleanFormula lemma =
        b.or(before(competitor, source), before(read.access().event(), competitor));
    return history.alternatives()
        ? b.implication(SymbolicReadEncoding.selected(fmgr, read, source), lemma)
        : lemma;
  }

  void printStatistics(PrintStream out) {
    out.println("Projected value queries:          " + projectedValueQueries);
    out.println("Projected value query cache hits: " + projectedValueCacheHits);
    out.println("Numeric-only forward checks:      " + numericForwardChecks);
    out.println("Reused lazy lemmas:               " + reusedLatest);
    out.println("Graph order checks:              " + graphChecks);
    out.println("Graph order rejections:          " + graphRejected);
    out.println("Graph order fallbacks:           " + graphFallbacks);
    out.println("Graph order decisions:           " + graphDecisions);
    out.println("Graph nodes built:               " + graphNodes);
    out.println("Graph memory choices:            " + graphMemoryChoices);
    out.println("Graph atomic choices:            " + graphAtomicChoices);
    out.println("Graph shared boundaries:         " + graphBoundaries);
    out.printf(java.util.Locale.ROOT, "Graph order time:                %.6fs%n", graphNanos / 1e9);
    out.println("Experimental mode:               " + experiment);
    out.println("Constraint pairs visited:        " + incrementalConstraints.pairsVisited());
    out.println("Encoding full builds:            " + incrementalConstraints.fullBuilds());
    out.println("Encoding delta builds:           " + incrementalConstraints.deltaBuilds());
    out.println("Active constraints submitted:    " + activeConstraints);
    out.println("Lazy candidate models:           " + lazyModels);
    out.println("Lazy latest-write lemmas:        " + lazyLemmas);
    out.printf(
        java.util.Locale.ROOT, "Lazy model check time:            %.6fs%n", modelNanos / 1e9);
    out.println("Abstract data constraints dropped: " + droppedData);
    out.println("Exact abstract-target checks:    " + exactTargetChecks);
    out.println("Spurious targets / refinements:  " + spuriousTargets);

    if (prefixProver != null) {
      prefixProver.printStatistics(out);
    }
    out.println("Solver requests:                 " + solverCalls);
    out.println("UNSAT core cache hits:           " + coreHits);
    out.println("Guarded constraints asserted:    " + guardsAdded);
    out.println("Persistent solver resets:        " + resets);
    out.println(
        "Constraints generated:           "
            + (fullConstraintsGenerated + incrementalConstraints.generated()));
    out.printf(java.util.Locale.ROOT, "Constraint construction time:    %.6fs%n", buildNanos / 1e9);
    out.printf(java.util.Locale.ROOT, "Solver interface time:           %.6fs%n", solveNanos / 1e9);
  }

  @Override
  public void close() {
    if (prefixProver != null) {
      prefixProver.close();
    }
    if (persistentProver != null) {
      persistentProver.close();
      persistentProver = null;
    }
  }

  List<String> witness(SymbolicHistory history) throws SolverException, InterruptedException {
    try (var prover = solver.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
      prover.push(formula(history));
      if (prover.isUnsat()) {
        throw new IllegalStateException("Infeasible target");
      }
      try (var model = prover.getModel()) {
        var events = new ArrayList<>(history.events().values());
        events.sort(
            Comparator.comparing((SymbolicHistory.Event e) -> model.evaluate(clock(e.id())))
                .thenComparing(SymbolicHistory.Event::id));
        List<String> trace = new ArrayList<>();
        for (var e : events) {
          String text = e.id() + " " + e.description();
          var read = history.reads().get(e.id());
          var write = history.writes().get(e.id());
          var access = read == null ? write : read.access();
          if (access != null && access.address() != null) {
            text += " [address=" + model.evaluate(access.address()) + "]";
          }
          if (read != null) {
            text +=
                " [rf="
                    + (history.alternatives()
                        ? read.sources().stream()
                            .filter(
                                source ->
                                    Boolean.TRUE.equals(
                                        model.evaluate(
                                            SymbolicReadEncoding.selected(fmgr, read, source))))
                            .findFirst()
                            .orElseThrow()
                        : read.source())
                    + ", value="
                    + model.evaluate(read.access().value())
                    + "]";
          }
          if (write != null) {
            text += " [" + write.location() + "=" + model.evaluate(write.value()) + "]";
          }
          trace.add(text);
        }
        return trace;
      }
    }
  }
}

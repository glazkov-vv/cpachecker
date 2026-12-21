// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Base64;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.log.LogManager;
import org.sosy_lab.cpachecker.cfa.CFA;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.core.defaults.formula.FormulaAbstractDomain;
import org.sosy_lab.cpachecker.core.defaults.formula.FormulaPrecision;
import org.sosy_lab.cpachecker.core.defaults.formula.FormulaPrecisionAdjustment;
import org.sosy_lab.cpachecker.core.defaults.formula.ScopedFormulaPrecision;
import org.sosy_lab.cpachecker.core.interfaces.AbstractDomain;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.Precision;
import org.sosy_lab.cpachecker.core.interfaces.PrecisionAdjustment;
import org.sosy_lab.cpachecker.exceptions.CPAException;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction;
import org.sosy_lab.cpachecker.util.predicates.bdd.BDDManagerFactory;
import org.sosy_lab.cpachecker.util.predicates.regions.SymbolicRegionManager;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.cpachecker.util.predicates.smt.Solver;
import org.sosy_lab.cpachecker.util.variableclassification.VariableClassification;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.api.SolverException;

/**
 * Predicate value abstraction and an optional precision-directed operational-history projection.
 */
final class SymbolicPredicateDomain implements AbstractDomain {
  @org.sosy_lab.common.configuration.Options(prefix = "cpa.symbolicThread.predicates")
  private static final class OperatorOptions {
    @org.sosy_lab.common.configuration.Option(
        secure = true,
        description = "Use alpha-invariant implication coverage at communication-free cuts")
    private boolean localCoverage = false;

    @org.sosy_lab.common.configuration.Option(
        secure = true,
        description =
            "Refine reusable current-value predicates before occurrence-specific write predicates")
    private boolean currentFirstRefinement = false;
  }

  private static final String PREFIX = "stm.interface.";
  private final Solver solver;
  private final FormulaManagerView fmgr;
  private final FormulaAbstraction abstraction;
  private final FormulaAbstractDomain coverage;
  private final FormulaAbstractDomain localCoverage;
  private final OperatorOptions operators;
  private final boolean bnbHeap;
  private long localCoverageChecks, localCoverageHits, deferredReadRefinements;
  private long recoveredValueCuts;
  private long recoveredValueNanos;
  private SymbolicHistoryAbstraction historyAbstraction;
  private final SymbolicCoarsePrecision coarse;
  private final SymbolicSourceAbstraction sourceAbstraction;
  private final Map<SymbolicThreadState, FormulaPrecision> adjusted = new java.util.WeakHashMap<>();
  private final SymbolicPredicatePrecision precision;
  final SymbolicConstraintPrecision constraints;
  final SymbolicWriteCatalogue catalogue;
  private long projections, predicatesUsed, nanos, coverageChecks, coverageHits;
  private int requestedPredicates;
  private final Set<Integer> rejectedSites = new LinkedHashSet<>();
  private int requestedSiteCount;
  private final boolean canonical =
      Boolean.parseBoolean(System.getProperty("symbolic.predicateCanonical", "true"));
  private long candidateHarvests, candidateNanos;

  SymbolicPredicateDomain(
      Solver pSolver,
      Configuration config,
      LogManager logger,
      ShutdownNotifier shutdown,
      CFA cfa,
      boolean pBnbHeap)
      throws InvalidConfigurationException {
    this(
        pSolver,
        config,
        logger,
        shutdown,
        cfa.getMachineModel(),
        cfa.getVarClassification(),
        List.of(),
        pBnbHeap);
  }

  SymbolicPredicateDomain(
      Solver pSolver,
      Configuration config,
      LogManager logger,
      ShutdownNotifier shutdown,
      MachineModel machine,
      Optional<VariableClassification> variables,
      Collection<BooleanFormula> initialPredicates)
      throws InvalidConfigurationException {
    this(pSolver, config, logger, shutdown, machine, variables, initialPredicates, false);
  }

  private SymbolicPredicateDomain(
      Solver pSolver,
      Configuration config,
      LogManager logger,
      ShutdownNotifier shutdown,
      MachineModel machine,
      Optional<VariableClassification> variables,
      Collection<BooleanFormula> initialPredicates,
      boolean pBnbHeap)
      throws InvalidConfigurationException {
    coarse = new SymbolicCoarsePrecision(config);
    configureHistory();
    sourceAbstraction = new SymbolicSourceAbstraction(config, coarse);
    bnbHeap = pBnbHeap;
    solver = pSolver;
    constraints = new SymbolicConstraintPrecision(solver, config, logger);
    fmgr = solver.getFormulaManager();
    catalogue = new SymbolicWriteCatalogue(fmgr, config);
    operators = new OperatorOptions();
    config.inject(operators);
    abstraction =
        new FormulaAbstraction(
            solver,
            System.getProperty("symbolic.predicateRegions", "BDD").equals("BDD")
                ? new BDDManagerFactory(config, logger).createRegionManager()
                : new SymbolicRegionManager(solver),
            shutdown,
            config);
    coverage =
        new FormulaAbstractDomain(
            abstraction,
            state ->
                eligible(state)
                    ? Optional.of(
                        new FormulaAbstractDomain.Summary(
                            shape(state),
                            data(state).stream()
                                .map(fmgr.getBooleanFormulaManager()::and)
                                .toList()))
                    : Optional.empty());
    localCoverage = new FormulaAbstractDomain(abstraction, new SymbolicLocalCoverage(fmgr));
    precision = new SymbolicPredicatePrecision(config, fmgr, initialPredicates);
  }

  private static String encode(String s) {
    return Base64.getUrlEncoder()
        .withoutPadding()
        .encodeToString(s.getBytes(StandardCharsets.UTF_8));
  }

  BitvectorFormula template(String name, BitvectorFormula term) {
    return fmgr.getBitvectorFormulaManager()
        .makeVariable(fmgr.getBitvectorFormulaManager().getLength(term), PREFIX + encode(name));
  }

  private void configureHistory() {
    historyAbstraction =
        new SymbolicHistoryAbstraction(
            coarse.frontier()
                ? SymbolicHistoryAbstraction.Mode.FRONTIER
                : SymbolicHistoryAbstraction.configuredMode(),
            SymbolicPathPrecision::event);
  }

  void installPrecision() {
    precision.install();
    constraints.install();
    catalogue.install();
    adjusted.clear();
    rejectedSites.clear();
    requestedSiteCount = 0;
    requestedPredicates = 0;
    configureHistory();
  }

  int requestedPredicates() {
    return requestedPredicates;
  }

  ScopedFormulaPrecision initialPrecision() {
    return precision.snapshot();
  }

  PrecisionAdjustment precisionAdjustment(PrecisionAdjustment after) {
    return new FormulaPrecisionAdjustment(abstraction, this::requestFor, after);
  }

  private Optional<FormulaPrecisionAdjustment.Request> requestFor(
      AbstractState state, Precision p, AbstractState fullState)
      throws CPAException, InterruptedException {
    SymbolicThreadState local;
    if (state instanceof SymbolicThreadState s) {
      local = s;
    } else if (state instanceof SymbolicThreadModularState s
        && (s.kind() == SymbolicThreadModularState.Kind.RUN
            || s.kind() == SymbolicThreadModularState.Kind.EMIT)) {
      local = s.local();
    } else {
      return Optional.empty();
    }
    // A refined heap cut can require the complete pointer expression (e.g. malloc success).
    // Only the edge precision selected by a rejected path bypasses this projection.
    if (bnbHeap) {
      // A new child inherits the parent's spawn cut. Its own first edge has not run yet.
      String cut =
          local.step() == 0 && !local.last().isEmpty()
              ? local.last().substring(0, local.last().lastIndexOf('/'))
              : local.actor() + "/" + (local.step() - 1);
      if (local.history().steps().containsKey(cut)) {
        return Optional.empty();
      }
    }
    // Function/type declarations have no symbolic transition. Their successor inherits the
    // previous abstract state unchanged, so there is no new formula to abstract.
    if (local.node().getNumEnteringEdges() == 1
        && local.node().getEnteringEdge(0)
            instanceof org.sosy_lab.cpachecker.cfa.model.c.CDeclarationEdge declaration
        && !(declaration.getDeclaration()
            instanceof org.sosy_lab.cpachecker.cfa.ast.c.CVariableDeclaration)) {
      return Optional.empty();
    }
    // Companion CPAs may provide control context through the standard composite-state API.
    // Reject a misaligned full-edge/microstep composition instead of abstracting at the wrong cut.
    var companion =
        org.sosy_lab.cpachecker.util.AbstractStates.extractStateByType(
            fullState, org.sosy_lab.cpachecker.cpa.location.LocationState.class);
    var location =
        companion == null
            ? org.sosy_lab.cpachecker.util.AbstractStates.extractLocation(fullState)
            : companion.getLocationNode();
    if (location == null) {
      location = local.node();
    }
    if (!location.equals(local.node())) {
      throw new CPAException("Formula abstraction and companion location CPA are out of sync");
    }
    if (p instanceof SymbolicThreadPrecision symbolic) {
      p = symbolic.predicates();
    }
    var requested =
        p instanceof FormulaPrecision fp
            ? fp
            : (p instanceof ScopedFormulaPrecision scoped ? scoped : initialPrecision())
                .at(precision.context(location));
    if (local.target() || requested.equals(adjusted.get(local))) {
      return Optional.empty();
    }
    var request = prepare(local, requested);
    return Optional.of(
        new FormulaPrecisionAdjustment.Request(
            request.formula(),
            request.currentValues(),
            request.precision(),
            formula -> {
              var next = (SymbolicThreadState) request.rebuild().apply(formula);
              if (state instanceof SymbolicThreadModularState s) {
                var publications =
                    s.publications().stream()
                        .filter(
                            publication ->
                                sourceAbstraction.retainPublication(publication, local, next))
                        .map(
                            publication -> {
                              if (!publication.effect().history().equals(local.history())) {
                                throw new IllegalStateException(
                                    "Publication must describe the completed local state");
                              }
                              return new SymbolicThreadModularState.Publication(
                                  publication.key(),
                                  new SymbolicThreadTransfer.Effect(
                                      publication.effect().event(), next.history()));
                            })
                        .toList();
                return new SymbolicThreadModularState(
                    s.kind(),
                    next,
                    s.pending(),
                    publications,
                    s.resolved(),
                    s.child(),
                    s.execution());
              }
              return next;
            }));
  }

  /** Compatibility helper for direct domain tests and the legacy standalone effect scheduler. */
  SymbolicThreadState project(SymbolicThreadState state)
      throws SolverException, InterruptedException {
    var request = prepare(state, initialPrecision().at(precision.context(state.node())));
    return (SymbolicThreadState)
        request
            .rebuild()
            .apply(
                abstraction.abstractFormula(
                    request.formula(),
                    request.currentValues(),
                    request.precision().predicates(),
                    request.precision().mode()));
  }

  /** SSA/trace bookkeeping belongs in this adapter, not in the formula abstraction module. */
  private FormulaPrecisionAdjustment.Request prepare(
      SymbolicThreadState state, FormulaPrecision requested) throws InterruptedException {
    long start = System.nanoTime();
    var bv = fmgr.getBitvectorFormulaManager();
    var b = fmgr.getBooleanFormulaManager();
    if (coarse.retainData(state.step())) {
      // Keep the existing SSA terms inside a block. Recording fresh slot copies on every
      // edge would grow the formula even when no value projection was requested.
      return new FormulaPrecisionAdjustment.Request(
          b.makeTrue(),
          Map.of(),
          new FormulaPrecision(requested.mode(), Set.of()),
          unused -> {
            var next = projectHistory(state);
            adjusted.put(next, requested);
            nanos += System.nanoTime() - start;
            return next;
          });
    }
    var history = new SymbolicHistory.Builder(state.history());
    Map<String, SymbolicThreadState.Value> locals = new LinkedHashMap<>();
    Map<Formula, Formula> current = new LinkedHashMap<>();
    Map<Formula, Formula> previous = new LinkedHashMap<>();
    Set<String> functions = new LinkedHashSet<>();
    functions.add(state.node().getFunctionName());
    state.stack().forEach(edge -> functions.add(edge.getPredecessor().getFunctionName()));
    for (var entry : state.locals().entrySet()) {
      String qualified = entry.getKey();
      int scope = qualified.indexOf("::");
      if (scope >= 0 && !functions.contains(qualified.substring(0, scope))) {
        continue;
      }
      var old = entry.getValue();
      var slot =
          bv.makeVariable(
              bv.getLength(old.formula()),
              "stm.live."
                  + state.actor()
                  + "."
                  + state.step()
                  + "."
                  + state.node().getNodeNumber()
                  + "."
                  + encode(qualified)
                  + ".b"
                  + bv.getLength(old.formula()));
      history.data.add(bv.equal(slot, old.formula()));
      locals.put(qualified, new SymbolicThreadState.Value(slot, old.type()));
      var name = template("L:" + qualified + ":" + bv.getLength(slot), slot);
      current.put(name, slot);
      previous.put(name, old.formula());
    }
    var returned = state.returned();
    if (returned != null) {
      var old = returned;
      var slot =
          bv.makeVariable(
              bv.getLength(old.formula()),
              "stm.live."
                  + state.actor()
                  + "."
                  + state.step()
                  + "."
                  + state.node().getNodeNumber()
                  + ".return.b"
                  + bv.getLength(old.formula()));
      history.data.add(bv.equal(slot, old.formula()));
      returned = new SymbolicThreadState.Value(slot, old.type());
      var name = template("R:return:" + bv.getLength(slot), slot);
      current.put(name, slot);
      previous.put(name, old.formula());
    }
    // These are the latest observations by this actor, not a simultaneous global memory valuation.
    Map<String, SymbolicHistory.Access> memory = new LinkedHashMap<>();
    state.history().reads().values().forEach(read -> latest(state, memory, read.access()));
    state.history().writes().values().forEach(write -> latest(state, memory, write));
    memory.forEach(
        (location, access) -> {
          if (!sourceAbstraction.retain(state, access)) {
            return;
          }
          if (access.value() instanceof BitvectorFormula term) {
            var name = template("M:" + location + ":" + bv.getLength(term), term);
            current.put(name, term);
            previous.put(name, term);
          }
        });
    // A previous or foreign write is live while it can be selected by a later read.
    // Give such payloads predicate names, not retained concrete definitions. Error-path
    // precision selects which occurrences and value relations need to survive a cut.
    state
        .history()
        .writes()
        .forEach(
            (event, access) -> {
              if (!sourceAbstraction.retain(state, access)) {
                return;
              }
              if (access.value() instanceof BitvectorFormula term) {
                var name =
                    template(
                        "W:" + event + ":" + access.location() + ":" + bv.getLength(term), term);
                current.put(name, term);
                previous.put(name, term);
              }
            });
    if (bnbHeap) {
      for (var event : state.history().events().values()) {
        var allocation = event.allocation();
        if (allocation != null) {
          var success = allocation.success();
          var name = template("H:" + allocation.object() + ":" + bv.getLength(success), success);
          current.put(name, success);
          previous.put(name, success);
        }
      }
      var accesses =
          java.util.stream.Stream.concat(
              state.history().writes().values().stream(),
              state.history().reads().values().stream().map(SymbolicHistory.Read::access));
      accesses
          .filter(a -> a.address() != null && sourceAbstraction.retain(state, a))
          .forEach(
              a -> {
                var address = a.address();
                if (!fmgr.extractVariableNames(address).isEmpty()) {
                  var name =
                      template(
                          "A:" + a.event() + ":" + a.location() + ":" + bv.getLength(address),
                          address);
                  current.put(name, address);
                  previous.put(name, address);
                }
              });
    }
    var aliased = history.build();
    Set<BooleanFormula> input = new LinkedHashSet<>(aliased.data());
    // RF equalities are part of the numeric semantics even though stored structurally.
    Map<Formula, Formula> readSources = new LinkedHashMap<>();
    for (var read : aliased.reads().values()) {
      if (read.sources().size() > 1) {
        // A multi-source read has no unconditional substitution. Keep its selector tied to
        // both payload and address when asking what the current predicate precision implies.
        input.add(SymbolicReadEncoding.domain(fmgr, read));
        for (String id : read.sources()) {
          var write = aliased.writes().get(id);
          input.add(
              b.implication(
                  SymbolicReadEncoding.selected(fmgr, read, id),
                  b.and(
                      fmgr.makeEqual(read.access().value(), write.value()),
                      SymbolicReadEncoding.sameAddress(fmgr, read.access(), write))));
        }
        continue;
      }
      var source = aliased.writes().get(read.source());
      if (source != null) {
        input.add(fmgr.makeEqual(read.access().value(), source.value()));
        if (source.address() != null) {
          input.add(SymbolicReadEncoding.sameAddress(fmgr, read.access(), source));
        }
        readSources.put(read.access().value(), source.value());
      }
    }
    // Trace metadata needs the control cut, not a retained copy of the pre-abstraction state.
    var cutLocation = state.node();
    java.util.function.Supplier<Set<String>> candidates =
        () -> {
          long candidateStart = System.nanoTime();
          Set<String> found = discover(input, current, previous);
          // Reveal RMW relations without keeping an intermediate read variable live.
          Set<BooleanFormula> sourceTerms = new LinkedHashSet<>();
          for (var clause : input) {
            sourceTerms.add(fmgr.substitute(clause, readSources));
          }
          found.addAll(discover(sourceTerms, current, previous));
          candidateHarvests++;
          candidateNanos += System.nanoTime() - candidateStart;
          return precision.locate(found, cutLocation, current.keySet());
        };
    if (Boolean.getBoolean("symbolic.predicateEagerCandidates")) {
      Set<String> eager = candidates.get();
      candidates = () -> eager;
    }
    Set<BooleanFormula> selected = new LinkedHashSet<>();
    Set<String> names = new LinkedHashSet<>();
    current.keySet().forEach(v -> names.addAll(fmgr.extractVariableNames(v)));
    for (var predicate : requested.predicates()) {
      if (names.containsAll(fmgr.extractVariableNames(predicate))) {
        selected.add(predicate);
      }
    }
    BooleanFormula abstractionInput =
        canonical ? normalizeInput(b.and(input), current, previous) : b.and(input);
    Map<Formula, Formula> abstractionInterface = new LinkedHashMap<>();
    current.forEach((name, term) -> abstractionInterface.put(name, canonical ? name : term));
    var savedReturn = returned;
    var savedCandidates = candidates;
    return new FormulaPrecisionAdjustment.Request(
        abstractionInput,
        abstractionInterface,
        new FormulaPrecision(requested.mode(), selected),
        summary -> {
          BooleanFormula value = fmgr.substitute(summary, current);
          // Derived summaries are not exact execution constraints in the recovery trace.
          Set<BooleanFormula> retained = new LinkedHashSet<>();
          if (!b.isTrue(value)) {
            retained.add(value);
          }
          if (aliased.alternatives()) {
            // RF correlation is structural. Dropping this guard would make independent
            // combinations of sources possible after the next precision adjustment.
            for (var clause : aliased.data()) {
              if (fmgr.extractVariableNames(clause).stream()
                  .anyMatch(n -> n.startsWith("stm.rfclock."))) {
                retained.add(clause);
              }
            }
          }
          constraints.retain(aliased.data(), retained);
          var projected = aliased.withData(retained);
          if (!current.isEmpty()) {
            projected =
                SymbolicPathTrace.annotate(
                    projected,
                    savedCandidates,
                    operators.currentFirstRefinement
                        ? () -> recoveredCurrentCandidates(aliased, current, cutLocation)
                        : Set::of);
          }
          var next =
              new SymbolicThreadState(
                  state.actor(),
                  state.node(),
                  state.step(),
                  Map.copyOf(locals),
                  state.stack(),
                  state.handles(),
                  state.heldLocks(),
                  state.atomicStack(),
                  state.pendingWrites(),
                  state.last(),
                  projected,
                  savedReturn,
                  state.target(),
                  state.exited());
          next = projectHistory(next);
          adjusted.put(next, requested);
          projections++;
          predicatesUsed += selected.size();
          nanos += System.nanoTime() - start;
          return next;
        });
  }

  private SymbolicThreadState projectHistory(SymbolicThreadState state) {
    // At empty site precision drop the catalogue first so unobserved writes do not
    // distinguish states. Keep this policy independent of the value block size.
    if (coarse.frontier()) {
      var next = state.withHistory(sourceAbstraction.project(state));
      return next.withHistory(historyAbstraction.project(next));
    }
    var next = state.withHistory(historyAbstraction.project(state));
    return next.withHistory(sourceAbstraction.project(next));
  }

  private BooleanFormula normalizeInput(
      BooleanFormula input, Map<Formula, Formula> current, Map<Formula, Formula> previous) {
    var b = fmgr.getBooleanFormulaManager();
    Map<Formula, Formula> toTemplate = new LinkedHashMap<>();
    current.forEach(
        (name, term) -> {
          if (fmgr.extractVariables(term).containsValue(term)) {
            toTemplate.putIfAbsent(term, name);
          }
        });
    // Current-slot = previous-variable is an exact copy definition. Eliminate the old
    // name immediately instead of sending that dead SSA alias through every abstraction.
    // Shared aliases retain their equalities because the first representative wins.
    previous.forEach(
        (name, term) -> {
          if (fmgr.extractVariables(term).containsValue(term)) {
            toTemplate.putIfAbsent(term, name);
          }
        });
    List<BooleanFormula> clauses = new ArrayList<>();
    clauses.add(fmgr.substitute(input, toTemplate));
    // Several interface names may designate one term. Preserve that aliasing explicitly;
    // conversely a constant interface term needs its defining equality in the query.
    current.forEach(
        (name, term) -> clauses.add(fmgr.substitute(fmgr.makeEqual(name, term), toTemplate)));
    BooleanFormula normalized = b.and(clauses);
    Map<Formula, Formula> hidden = new LinkedHashMap<>();
    var variables = new java.util.TreeMap<>(fmgr.extractVariables(normalized));
    variables.forEach(
        (name, term) -> {
          if (!name.startsWith(PREFIX)) {
            hidden.put(
                term,
                fmgr.makeVariable(
                    fmgr.getFormulaType(term),
                    "stm.hidden."
                        + hidden.size()
                        + "."
                        + encode(fmgr.getFormulaType(term).toString())));
          }
        });
    normalized = fmgr.substitute(normalized, hidden);
    return normalized;
  }

  private Set<String> recoveredCurrentCandidates(
      SymbolicHistory cut,
      Map<Formula, Formula> current,
      org.sosy_lab.cpachecker.cfa.model.CFANode location) {
    long start = System.nanoTime();
    try {
      return computeRecoveredCurrentCandidates(cut, current, location);
    } finally {
      recoveredValueNanos += System.nanoTime() - start;
    }
  }

  private Set<String> computeRecoveredCurrentCandidates(
      SymbolicHistory cut,
      Map<Formula, Formula> current,
      org.sosy_lab.cpachecker.cfa.model.CFANode location) {
    var recovered = SymbolicPathTrace.recoverForRefinement(cut.trace());
    if (recovered.history() == null) {
      return Set.of();
    }
    Map<Formula, Formula> values = new LinkedHashMap<>();
    current.forEach(
        (name, term) -> {
          String role =
              new String(
                  Base64.getUrlDecoder()
                      .decode(
                          fmgr.extractVariableNames(name)
                              .iterator()
                              .next()
                              .substring(PREFIX.length())),
                  StandardCharsets.UTF_8);
          if (!role.startsWith("W:") && !role.startsWith("A:")) {
            values.put(name, term);
          }
        });
    if (values.isEmpty()) {
      return Set.of();
    }
    Set<BooleanFormula> exactData = new LinkedHashSet<>(recovered.history().data());
    recovered
        .history()
        .reads()
        .values()
        .forEach(
            read -> {
              var source = recovered.history().writes().get(read.source());
              if (source != null) {
                exactData.add(fmgr.makeEqual(read.access().value(), source.value()));
                if (source.address() != null) {
                  exactData.add(SymbolicReadEncoding.sameAddress(fmgr, read.access(), source));
                }
              }
            });
    try {
      var projected =
          abstraction.projectCurrent(fmgr.getBooleanFormulaManager().and(exactData), values);
      Set<String> result = new LinkedHashSet<>();
      for (var atom : fmgr.extractAtoms(projected.formula(), false)) {
        if (!fmgr.extractVariableNames(atom).isEmpty()) {
          result.add(encode(fmgr.dumpFormula(atom).toString()));
        }
      }
      recoveredValueCuts++;
      return precision.locate(result, location, values.keySet());
    } catch (InterruptedException interrupted) {
      // Candidate generation is optional; preserve cancellation for the enclosing solver/analysis.
      Thread.currentThread().interrupt();
      return Set.of();
    }
  }

  private static void latest(
      SymbolicThreadState state,
      Map<String, SymbolicHistory.Access> memory,
      SymbolicHistory.Access access) {
    var event = state.history().events().get(access.event());
    if (event == null || !event.actor().equals(state.actor())) {
      return;
    }
    var old = memory.get(access.location());
    if (old == null || occurrence(access.event()) >= occurrence(old.event())) {
      memory.put(access.location(), access);
    }
  }

  private static long occurrence(String id) {
    int last = id.lastIndexOf('/');
    int before = id.lastIndexOf('/', last - 1);
    return (Long.parseLong(id.substring(before + 1, last)) << 32)
        + Long.parseLong(id.substring(last + 1));
  }

  private Set<String> discover(
      Set<BooleanFormula> input, Map<Formula, Formula> current, Map<Formula, Formula> previous) {
    Map<Formula, Formula> inverse = new LinkedHashMap<>();
    current.forEach(
        (name, term) -> {
          if (!fmgr.extractVariableNames(term).isEmpty()) {
            inverse.put(term, name);
          }
        });
    previous.forEach(
        (name, term) -> {
          // Replace old variables, not compound expressions: replacing a returned x+1
          // wholesale would turn its defining alias into R=R and lose the useful R=x+1 atom.
          if (fmgr.extractVariables(term).containsValue(term)) {
            inverse.put(term, name);
          }
        });
    Set<BooleanFormula> candidates = new LinkedHashSet<>();
    // Compute the connected components of the variable co-occurrence graph once per
    // cut. A driver may have hundreds of live interface slots, most unrelated.
    Map<String, Set<String>> components = new LinkedHashMap<>();
    for (BooleanFormula clause : input) {
      for (BooleanFormula atom : fmgr.extractAtoms(clause, false)) {
        connect(components, fmgr.extractVariableNames(atom));
        BooleanFormula candidate = fmgr.substitute(atom, inverse);
        var variables = fmgr.extractVariableNames(candidate);
        if (!variables.isEmpty() && variables.stream().allMatch(n -> n.startsWith(PREFIX))) {
          candidates.add(candidate);
        }
      }
    }
    // Alias and pair predicates supply relational vocabulary; the abstraction engine decides
    // which combinations hold. Merely suggesting an equality does not assume it is true.
    Map<String, List<Formula>> byComponent = new LinkedHashMap<>();
    Map<Formula, List<Formula>> aliases = new LinkedHashMap<>();
    current.forEach(
        (name, term) -> {
          var peers = new LinkedHashSet<Formula>();
          var same = aliases.computeIfAbsent(term, unused -> new ArrayList<>());
          peers.addAll(same);
          same.add(name);
          for (var variable : fmgr.extractVariableNames(term)) {
            var group = components.get(variable);
            String key = group == null ? variable : group.iterator().next();
            var previousNames = byComponent.computeIfAbsent(key, unused -> new ArrayList<>());
            peers.addAll(previousNames);
            previousNames.add(name);
          }
          peers.remove(name);
          for (var peer : peers) {
            if (fmgr.getFormulaType(peer).equals(fmgr.getFormulaType(name))) {
              candidates.add(fmgr.makeEqual(peer, name));
            }
          }
        });
    Set<String> result = new LinkedHashSet<>();
    for (var candidate : candidates) {
      result.add(encode(fmgr.dumpFormula(candidate).toString()));
    }
    return result;
  }

  private static void connect(Map<String, Set<String>> components, Set<String> variables) {
    if (variables.size() < 2) {
      return;
    }
    Set<String> group = new LinkedHashSet<>();
    for (var variable : variables) {
      var previous = components.get(variable);
      if (previous == null) {
        group.add(variable);
        components.put(variable, group);
      } else if (previous != group) {
        // Merge smaller into larger. All names in a component share one set.
        if (previous.size() > group.size()) {
          var smaller = group;
          group = previous;
          previous = smaller;
        }
        group.addAll(previous);
        for (String name : previous) {
          components.put(name, group);
        }
      }
    }
  }

  boolean continueBatch(long rejected, int newSites) {
    return coarse.batch() && !coarse.full(rejected, newSites);
  }

  int refine(
      SymbolicPathTrace.Recovery recovered,
      SymbolicHistory candidate,
      SymbolicHistorySolver checker)
      throws InterruptedException {
    int keys = catalogue.request(recovered.demands());
    if (constraints.enabled()
        && recovered.history() != null
        && constraints.learn(recovered.history(), candidate, checker)) {
      return requestedSiteCount + constraints.pendingCount() + keys;
    }
    return refine(recovered) + constraints.pendingCount() + keys;
  }

  int refine(SymbolicPathTrace.Recovery recovered) {
    if (coarse.causal()) {
      // Only rejected causal ancestry is promoted. The next restart uses the existing BnB
      // exact-cut policy there, including source selection for all reads on that path.
      if (!recovered.deferredSites().isEmpty()) {
        deferredReadRefinements++;
      }
      // Accumulate in the output precision only. The precision currently in use is immutable
      // throughout the pass, so coverage never has to compare states of different precisions.
      if (rejectedSites.addAll(recovered.sites())) {
        requestedSiteCount = SymbolicPathPrecision.requestRefinement(rejectedSites);
      }
      return requestedSiteCount;
    }
    // Forgotten temporal constraints can also cause a satisfiable abstract target. Request
    // history sites from THIS rejected causal path, even if exact recovery was structurally valid.
    var requiredSites =
        !recovered.deferredSites().isEmpty()
            ? recovered.deferredSites()
            : (recovered.history() == null || historyAbstraction.enabled())
                ? recovered.sites()
                : Set.<Integer>of();
    int sites = SymbolicPathPrecision.requestRefinement(requiredSites);
    if (!recovered.deferredSites().isEmpty()) {
      deferredReadRefinements++;
    }
    String output =
        SymbolicPathPrecision.nativeMode()
            ? ""
            : System.getProperty("symbolic.refinementOutput", "");
    Path outputPath = output.isEmpty() ? null : Path.of(output);
    if (operators.currentFirstRefinement) {
      requestedPredicates =
          precision.refineCurrentFirst(
              recovered.candidates(), recovered::currentCandidates, outputPath);
    } else {
      requestedPredicates = precision.refine(recovered.candidates(), outputPath);
    }
    if (bnbHeap && sites + requestedPredicates == 0) {
      return SymbolicPathPrecision.requestRefinement(recovered.sites());
    }
    return sites + requestedPredicates;
  }

  @Override
  public AbstractState join(AbstractState a, AbstractState b) {
    throw new UnsupportedOperationException("Predicate value experiment uses merge-sep");
  }

  private static boolean eligible(AbstractState state) {
    if (state instanceof SymbolicThreadState s) {
      return !s.target();
    }
    if (state instanceof SymbolicThreadModularState s) {
      return !s.isTarget()
          && (s.kind() == SymbolicThreadModularState.Kind.RUN
              || s.kind() == SymbolicThreadModularState.Kind.EMIT
              || s.kind() == SymbolicThreadModularState.Kind.PROJECTION);
    }
    return false;
  }

  private static Object shape(AbstractState state) {
    if (state instanceof SymbolicThreadState s) {
      return s.withHistory(s.history().withData(Set.of()));
    }
    var s = (SymbolicThreadModularState) state;
    var publications =
        s.publications().stream()
            .map(
                p ->
                    new SymbolicThreadModularState.Publication(
                        p.key(),
                        new SymbolicThreadTransfer.Effect(
                            p.effect().event(), p.effect().history().withData(Set.of()))))
            .toList();
    return new SymbolicThreadModularState(
        s.kind(),
        (SymbolicThreadState) shape(s.local()),
        s.pending(),
        publications,
        s.resolved(),
        s.child(),
        s.execution());
  }

  private static List<Set<BooleanFormula>> data(AbstractState state) {
    if (state instanceof SymbolicThreadState s) {
      return List.of(s.history().data());
    }
    var s = (SymbolicThreadModularState) state;
    List<Set<BooleanFormula>> result = new ArrayList<>();
    result.add(s.local().history().data());
    s.publications().forEach(p -> result.add(p.effect().history().data()));
    return result;
  }

  @Override
  public boolean isLessOrEqual(AbstractState a, AbstractState c)
      throws CPAException, InterruptedException {
    if (a.equals(c)) {
      return true;
    }
    if (operators.localCoverage) {
      localCoverageChecks++;
      if (localCoverage.isLessOrEqual(a, c)) {
        localCoverageHits++;
        return true;
      }
    }
    if (!eligible(a) || !eligible(c) || !shape(a).equals(shape(c))) {
      return false;
    }
    coverageChecks++;
    boolean result = coverage.isLessOrEqual(a, c);
    if (result) {
      coverageHits++;
    }
    return result;
  }

  long summaryCacheHits() {
    return abstraction.cacheHits();
  }

  void printStatistics(PrintStream out) {
    sourceAbstraction.printStatistics(out);
    out.println("Coarse precision policy:         " + coarse.mode());
    coarse.printStatistics(out);
    constraints.printStatistics(out);
    catalogue.printStatistics(out);
    out.println("Canonical local coverage checks:  " + localCoverageChecks);
    out.println("Canonical local coverage hits:    " + localCoverageHits);
    out.println("Deferred read refinements:        " + deferredReadRefinements);
    out.println("Error-path current-value cuts:    " + recoveredValueCuts);
    out.printf(
        java.util.Locale.ROOT,
        "Error-path current-value time:    %.6fs%n",
        recoveredValueNanos / 1e9);
    historyAbstraction.printStatistics(out);
    out.println("Error-path predicate harvests:    " + candidateHarvests);
    out.printf(
        java.util.Locale.ROOT, "Predicate candidate harvest time: %.6fs%n", candidateNanos / 1e9);
    out.println("Canonical value summary cache hits: " + summaryCacheHits());
    out.println("Representable formula reuses:     " + abstraction.representableInputs());
    out.println("Boolean abstraction all-SAT calls: " + abstraction.allSatCalls());
    out.println("Boolean abstraction all-SAT models: " + abstraction.allSatModels());
    out.println("Abstraction predicates retained:   " + abstraction.selectedPredicates());
    out.println("Abstraction predicates discarded:  " + abstraction.irrelevantPredicates());
    out.println("Requested value predicates:       " + requestedPredicates);
    out.println("Value predicate precision:        " + precision.size());
    out.println("Value predicate scope:            " + precision.scopeName());
    out.println("Value predicate contexts:         " + precision.contexts());
    out.println("Value predicate propagation:      " + precision.propagationName());
    out.println("Value predicate abstraction:      " + precision.abstractionName());
    out.println("Value predicate abstractions:     " + projections);
    out.println("Value predicates used:            " + predicatesUsed);
    out.println("Value coverage checks:            " + coverageChecks);
    out.println("Value coverage hits:              " + coverageHits);
    out.printf(java.util.Locale.ROOT, "Value abstraction time:           %.6fs%n", nanos / 1e9);
  }
}

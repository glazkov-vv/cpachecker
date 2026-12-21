// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.util.predicates.abstraction;

import java.util.ArrayList;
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
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;
import org.sosy_lab.cpachecker.util.predicates.regions.Region;
import org.sosy_lab.cpachecker.util.predicates.regions.RegionManager;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.cpachecker.util.predicates.smt.Solver;
import org.sosy_lab.java_smt.api.BasicProverEnvironment.AllSatCallback;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.api.FunctionDeclaration;
import org.sosy_lab.java_smt.api.FunctionDeclarationKind;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;
import org.sosy_lab.java_smt.api.visitors.DefaultFormulaVisitor;

/**
 * Formula-only forgetting and predicate abstraction. No program, SSA naming convention, CPA state,
 * history, or effect representation is known here. Instances belong to one solver context/thread.
 *
 * <p>The interface maps canonical output variables to their current input terms. Outputs mention
 * only these canonical variables. Other input variables are existentially hidden. The fast
 * projection solves definitions and then drops whole unresolved conjuncts; predicate abstraction
 * instead queries the original formula and preserves the strongest result in its chosen domain.
 */
public final class FormulaAbstraction {
  @Options(prefix = "cpa.formulaAbstraction")
  private static final class PolicyOptions {
    @Option(
        secure = true,
        description = "Reuse inputs already expressible in the chosen Boolean predicate vocabulary")
    private boolean reuseRepresentableInputs = false;

    @Option(
        secure = true,
        description =
            "Use PredicateCPA-style input-variable predicate relevance (may weaken precision)")
    private boolean filterIrrelevantPredicates = false;

    private PolicyOptions() {}

    private PolicyOptions(boolean reuse) {
      reuseRepresentableInputs = reuse;
    }
  }

  public enum Mode {
    PROJECT,
    CARTESIAN,
    BOOLEAN
  }

  /** exact is guaranteed when no unresolved conjunct had to be discarded. */
  public record Projection(BooleanFormula formula, int eliminatedVariables, int droppedConjuncts) {
    public boolean exact() {
      return droppedConjuncts == 0;
    }
  }

  private record Binding(
      BooleanFormula formula,
      Map<Formula, Formula> names,
      Map<Formula, Formula> restore,
      Set<String> currentNames) {}

  private record Definition(Formula variable, Formula value) {}

  private record Reduced(BooleanFormula formula, int eliminated) {}

  private record Key(
      BooleanFormula formula,
      Map<Formula, Formula> current,
      Set<BooleanFormula> predicates,
      Mode mode) {}

  private final Solver solver;
  private final FormulaManagerView fmgr;
  private final RegionManager regions;
  private final ShutdownNotifier shutdown;
  private final Map<BooleanFormula, Region> predicateRegions = new LinkedHashMap<>();
  private final Map<Region, BooleanFormula> regionPredicates = new LinkedHashMap<>();
  private final Map<Key, BooleanFormula> cache = new LinkedHashMap<>();
  private long freshId;
  private long cacheHits;
  private final boolean reuseRepresentableInputs;
  private final boolean filterIrrelevantPredicates;
  private long representableInputs, allSatCalls, allSatModels;
  private long selectedPredicates, irrelevantPredicates;

  public FormulaAbstraction(Solver pSolver, RegionManager pRegions, ShutdownNotifier pShutdown) {
    this(pSolver, pRegions, pShutdown, false);
  }

  public FormulaAbstraction(
      Solver pSolver, RegionManager pRegions, ShutdownNotifier pShutdown, Configuration config)
      throws InvalidConfigurationException {
    this(pSolver, pRegions, pShutdown, configuredOptions(config));
  }

  public FormulaAbstraction(
      Solver pSolver,
      RegionManager pRegions,
      ShutdownNotifier pShutdown,
      boolean pReuseRepresentableInputs) {
    this(pSolver, pRegions, pShutdown, new PolicyOptions(pReuseRepresentableInputs));
  }

  private FormulaAbstraction(
      Solver pSolver, RegionManager pRegions, ShutdownNotifier pShutdown, PolicyOptions options) {
    solver = pSolver;
    fmgr = solver.getFormulaManager();
    regions = pRegions;
    shutdown = pShutdown;
    reuseRepresentableInputs = options.reuseRepresentableInputs;
    filterIrrelevantPredicates = options.filterIrrelevantPredicates;
  }

  private static PolicyOptions configuredOptions(Configuration config)
      throws InvalidConfigurationException {
    var options = new PolicyOptions();
    config.inject(options);
    return options;
  }

  public long selectedPredicates() {
    return selectedPredicates;
  }

  public long irrelevantPredicates() {
    return irrelevantPredicates;
  }

  public long representableInputs() {
    return representableInputs;
  }

  public long allSatCalls() {
    return allSatCalls;
  }

  public long allSatModels() {
    return allSatModels;
  }

  public long cacheHits() {
    return cacheHits;
  }

  /**
   * Solve hidden SSA/copy definitions, then conservatively discard unresolved old-value clauses.
   */
  public Projection projectCurrent(
      BooleanFormula formula, Map<? extends Formula, ? extends Formula> current)
      throws InterruptedException {
    Binding binding = bind(formula, current);
    Reduced reduced = eliminateDefinitions(binding.formula(), binding.currentNames());
    Set<BooleanFormula> kept = new LinkedHashSet<>();
    int dropped = 0;
    for (var clause : fmgr.getBooleanFormulaManager().toConjunctionArgs(reduced.formula(), true)) {
      if (binding.currentNames().containsAll(fmgr.extractVariableNames(clause))) {
        kept.add(clause);
      } else {
        // Dropping part of a disjunction could strengthen the formula. Drop the whole conjunct.
        dropped++;
      }
    }
    BooleanFormula result =
        fmgr.substitute(fmgr.getBooleanFormulaManager().and(kept), binding.restore());
    requireCurrent(result, variableNames(current.keySet()));
    return new Projection(result, reduced.eliminated(), dropped);
  }

  /** Predicates use canonical current names, never historical/input-only variables. */
  public BooleanFormula abstractFormula(
      BooleanFormula formula,
      Map<? extends Formula, ? extends Formula> current,
      Collection<BooleanFormula> predicates,
      Mode mode)
      throws SolverException, InterruptedException {
    Set<String> currentNames = variableNames(current.keySet());
    for (var predicate : predicates) {
      requireCurrent(predicate, currentNames);
    }
    var key = new Key(formula, Map.copyOf(current), Set.copyOf(predicates), mode);
    BooleanFormula old = cache.get(key);
    if (old != null) {
      cacheHits++;
      return old;
    }
    BooleanFormula result;
    if (mode == Mode.PROJECT) {
      result = projectCurrent(formula, current).formula();
    } else {
      Binding binding = bind(formula, current);
      BooleanFormula input =
          eliminateDefinitions(binding.formula(), binding.currentNames()).formula();
      if (filterIrrelevantPredicates) {
        var selected =
            FormulaPredicateSelection.relevantToInput(fmgr, input, binding.names(), predicates);
        irrelevantPredicates += predicates.size() - selected.size();
        predicates = selected;
      }
      selectedPredicates += predicates.size();
      // Do not feed the lossy clause projection into the predicate operators. Hidden variables
      // remain in this query and are existentially interpreted by satisfiability/all-SAT.
      if (mode == Mode.BOOLEAN
          && reuseRepresentableInputs
          && representable(input, binding.names(), predicates)) {
        // This is an exact Boolean abstraction in SMT semantics. No existential variables
        // remain outside selected atoms. Even theory-inconsistent predicate valuations do
        // not need enumerating: the output is a formula, not an unconstrained Boolean cube.
        // The CPA operator removes bottom syntactically. Preserve that behavior even for
        // theory-inconsistent combinations that the formula simplifier does not recognize.
        var b = fmgr.getBooleanFormulaManager();
        result =
            b.isFalse(input) || (!b.isTrue(input) && solver.isUnsat(input))
                ? b.makeFalse()
                : fmgr.substitute(input, binding.restore());
        representableInputs++;
      } else if (mode == Mode.BOOLEAN && !predicates.isEmpty()) {
        // All-SAT already returns the empty region for UNSAT input. Do not solve it twice.
        result = booleanAbstraction(input, binding.names(), predicates);
      } else if (solver.isUnsat(input)) {
        result = fmgr.getBooleanFormulaManager().makeFalse();
      } else if (predicates.isEmpty()) {
        result = fmgr.getBooleanFormulaManager().makeTrue();
      } else {
        result = cartesian(input, binding.names(), predicates);
      }
    }
    requireCurrent(result, currentNames);
    if (cache.size() >= 4096) {
      cache.clear();
    }
    cache.put(key, result);
    return result;
  }

  private boolean representable(
      BooleanFormula input, Map<Formula, Formula> names, Collection<BooleanFormula> predicates) {
    Set<BooleanFormula> available = new LinkedHashSet<>();
    for (var predicate : predicates) {
      var instantiated = fmgr.substitute(predicate, names);
      available.add(fmgr.stripNegation(instantiated).orElse(instantiated));
    }
    return available.containsAll(fmgr.extractAtoms(input, false));
  }

  public boolean implies(BooleanFormula stronger, BooleanFormula weaker)
      throws SolverException, InterruptedException {
    var b = fmgr.getBooleanFormulaManager();
    return stronger.equals(weaker)
        || b.isTrue(weaker)
        || solver.isUnsat(b.and(stronger, b.not(weaker)));
  }

  public boolean isFalse(BooleanFormula formula) {
    return fmgr.getBooleanFormulaManager().isFalse(formula);
  }

  private BooleanFormula cartesian(
      BooleanFormula input, Map<Formula, Formula> names, Collection<BooleanFormula> predicates)
      throws SolverException, InterruptedException {
    var b = fmgr.getBooleanFormulaManager();
    List<BooleanFormula> facts = new ArrayList<>();
    // The caller already checked satisfiability. Reuse explicitly retained literals
    // at successive cuts before asking the solver for further consequences.
    var conjuncts = b.toConjunctionArgs(input, true);
    for (var predicate : new LinkedHashSet<>(predicates)) {
      shutdown.shutdownIfNecessary();
      BooleanFormula instantiated = fmgr.substitute(predicate, names);
      if (conjuncts.contains(instantiated)) {
        facts.add(predicate);
      } else if (conjuncts.contains(b.not(instantiated))) {
        facts.add(b.not(predicate));
      } else if (solver.isUnsat(b.and(input, b.not(instantiated)))) {
        facts.add(predicate);
      } else if (solver.isUnsat(b.and(input, instantiated))) {
        facts.add(b.not(predicate));
      }
    }
    return b.and(facts);
  }

  private BooleanFormula booleanAbstraction(
      BooleanFormula input, Map<Formula, Formula> names, Collection<BooleanFormula> predicates)
      throws SolverException, InterruptedException {
    var b = fmgr.getBooleanFormulaManager();
    allSatCalls++;
    Map<BooleanFormula, Region> proxies = new LinkedHashMap<>();
    List<BooleanFormula> definitions = new ArrayList<>();
    Set<String> occupied = new LinkedHashSet<>(fmgr.extractVariableNames(input));
    for (var predicate : new LinkedHashSet<>(predicates)) {
      var instantiated = fmgr.substitute(predicate, names);
      occupied.addAll(fmgr.extractVariableNames(instantiated));
    }
    for (var predicate : new LinkedHashSet<>(predicates)) {
      Region region =
          predicateRegions.computeIfAbsent(
              predicate,
              unused ->
                  regions
                          instanceof
                          org.sosy_lab.cpachecker.util.predicates.regions.SymbolicRegionManager
                                  symbolic
                      ? symbolic.createPredicate(predicate)
                      : regions.createPredicate());
      regionPredicates.put(region, predicate);
      var proxy = b.makeVariable(freshName(occupied));
      proxies.put(proxy, region);
      definitions.add(b.equivalence(proxy, fmgr.substitute(predicate, names)));
    }
    try (var builder = regions.builder(shutdown);
        var prover = solver.newProverEnvironment(ProverOptions.GENERATE_ALL_SAT)) {
      prover.push(input);
      prover.push(b.and(definitions));
      Region result =
          prover.allSat(
              new AllSatCallback<Region>() {
                @Override
                public void apply(List<BooleanFormula> model) {
                  allSatModels++;
                  builder.startNewConjunction();
                  for (var literal : model) {
                    var negated = fmgr.stripNegation(literal);
                    Region region = proxies.get(negated.orElse(literal));
                    if (region == null) {
                      throw new IllegalStateException("Unknown all-SAT predicate");
                    }
                    if (negated.isPresent()) {
                      builder.addNegativeRegion(region);
                    } else {
                      builder.addPositiveRegion(region);
                    }
                  }
                  builder.finishConjunction();
                }

                @Override
                public Region getResult() throws InterruptedException {
                  return builder.getResult();
                }
              },
              List.copyOf(proxies.keySet()));
      return asFormula(result, new LinkedHashMap<>());
    }
  }

  private BooleanFormula asFormula(Region region, Map<Region, BooleanFormula> memo)
      throws InterruptedException {
    shutdown.shutdownIfNecessary();
    if (regions
        instanceof org.sosy_lab.cpachecker.util.predicates.regions.SymbolicRegionManager symbolic) {
      return symbolic.toFormula(region);
    }
    var b = fmgr.getBooleanFormulaManager();
    if (region.isTrue()) {
      return b.makeTrue();
    }
    if (region.isFalse()) {
      return b.makeFalse();
    }
    var old = memo.get(region);
    if (old != null) {
      return old;
    }
    var parts = regions.getIfThenElse(region);
    BooleanFormula predicate = regionPredicates.get(parts.condition());
    if (predicate == null) {
      throw new IllegalStateException("Unregistered predicate region");
    }
    var result =
        b.ifThenElse(
            predicate, asFormula(parts.thenBranch(), memo), asFormula(parts.elseBranch(), memo));
    memo.put(region, result);
    return result;
  }

  private Binding bind(BooleanFormula input, Map<? extends Formula, ? extends Formula> current) {
    if (current.entrySet().stream().allMatch(e -> e.getKey().equals(e.getValue()))) {
      // The caller already supplied canonical variables: there is no renaming or capture to
      // resolve. Avoid creating and then eliminating a temporary alias for every live value.
      if (current.keySet().stream().anyMatch(name -> !isVariable(name))) {
        throw new IllegalArgumentException("Current interface keys must be variables");
      }
      return new Binding(input, Map.of(), Map.of(), variableNames(current.keySet()));
    }
    Set<String> occupied = new LinkedHashSet<>(fmgr.extractVariableNames(input));
    occupied.addAll(variableNames(current.keySet()));
    current.values().forEach(value -> occupied.addAll(fmgr.extractVariableNames(value)));
    Map<Formula, Formula> names = new LinkedHashMap<>();
    Map<Formula, Formula> restore = new LinkedHashMap<>();
    List<BooleanFormula> clauses = new ArrayList<>();
    clauses.add(input);
    Set<String> currentNames = new LinkedHashSet<>();
    current.forEach(
        (name, value) -> {
          if (!isVariable(name) || !fmgr.getFormulaType(name).equals(fmgr.getFormulaType(value))) {
            throw new IllegalArgumentException(
                "Current interface needs same-typed variable-to-term bindings");
          }
          String fresh = freshName(occupied);
          Formula output = fmgr.makeVariable(fmgr.getFormulaType(name), fresh);
          names.put(name, output);
          restore.put(output, name);
          currentNames.add(fresh);
          clauses.add(fmgr.makeEqual(output, value));
        });
    // Fresh output names prevent capture when canonical x is also the old x in x' = x + 1.
    return new Binding(fmgr.getBooleanFormulaManager().and(clauses), names, restore, currentNames);
  }

  private String freshName(Set<String> occupied) {
    String name;
    do {
      name = "__formula_abstraction." + freshId++;
    } while (!occupied.add(name));
    return name;
  }

  private Reduced eliminateDefinitions(BooleanFormula input, Set<String> keep)
      throws InterruptedException {
    BooleanFormula result = fmgr.simplify(input);
    int eliminated = 0;
    while (true) {
      shutdown.shutdownIfNecessary();
      Optional<Definition> chosen = Optional.empty();
      for (var clause : fmgr.getBooleanFormulaManager().toConjunctionArgs(result, true)) {
        chosen = definition(clause, keep);
        if (chosen.isPresent()) {
          break;
        }
      }
      if (chosen.isEmpty()) {
        return new Reduced(result, eliminated);
      }
      var definition = chosen.orElseThrow();
      result =
          fmgr.simplify(fmgr.substitute(result, Map.of(definition.variable(), definition.value())));
      eliminated++;
    }
  }

  private Optional<Definition> definition(BooleanFormula clause, Set<String> keep) {
    return fmgr.visit(
        clause,
        new DefaultFormulaVisitor<Optional<Definition>>() {
          @Override
          protected Optional<Definition> visitDefault(Formula f) {
            return Optional.empty();
          }

          @Override
          public Optional<Definition> visitFunction(
              Formula f, List<Formula> args, FunctionDeclaration<?> declaration) {
            if (declaration.getKind() != FunctionDeclarationKind.EQ || args.size() != 2) {
              return Optional.empty();
            }
            for (int direction = 0; direction < 2; direction++) {
              Formula variable = args.get(direction);
              Formula value = args.get(1 - direction);
              var names = fmgr.extractVariableNames(variable);
              if (isVariable(variable)
                  && java.util.Collections.disjoint(names, keep)
                  && java.util.Collections.disjoint(names, fmgr.extractVariableNames(value))) {
                return Optional.of(new Definition(variable, value));
              }
            }
            return Optional.empty();
          }
        });
  }

  private boolean isVariable(Formula formula) {
    return fmgr.visit(
        formula,
        new DefaultFormulaVisitor<Boolean>() {
          @Override
          protected Boolean visitDefault(Formula f) {
            return false;
          }

          @Override
          public Boolean visitFreeVariable(Formula f, String name) {
            return true;
          }
        });
  }

  private Set<String> variableNames(Collection<? extends Formula> formulas) {
    Set<String> names = new LinkedHashSet<>();
    formulas.forEach(formula -> names.addAll(fmgr.extractVariableNames(formula)));
    return names;
  }

  private void requireCurrent(BooleanFormula formula, Set<String> names) {
    if (!names.containsAll(fmgr.extractVariableNames(formula))) {
      throw new IllegalArgumentException("Formula or predicate mentions a non-current variable");
    }
  }
}

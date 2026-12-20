// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;
import java.util.logging.Level;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;
import org.sosy_lab.common.log.LogManager;
import org.sosy_lab.cpachecker.util.predicates.smt.Solver;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.InterpolatingProverEnvironment;
import org.sosy_lab.java_smt.api.SolverException;

/** Learn which occurrence-specific data clauses should survive subsequent abstraction cuts. */
@Options(prefix = "cpa.symbolicThread")
final class SymbolicConstraintPrecision {
  enum Mode {
    OFF,
    CORE,
    MINIMAL,
    INTERPOLATE
  }

  @Option(secure = true, description = "Preserve forgotten data from exact UNSAT error paths")
  private Mode constraintPrecision = Mode.OFF;

  // A rule is a conditional projection policy, never a global assumption about a write.
  // Different control paths can give the same occurrence symbol different definitions.
  record Rule(Set<BooleanFormula> premises, BooleanFormula summary) {
    Rule {
      premises = Set.copyOf(premises);
    }

    void retain(Set<BooleanFormula> input, Set<BooleanFormula> output) {
      if (input.contains(summary) || input.containsAll(premises)) {
        output.add(summary);
      } else {
        // Premises may arrive from different producers or across successive cuts.
        for (var clause : premises) {
          if (input.contains(clause)) {
            output.add(clause);
          }
        }
      }
    }
  }

  private final Solver solver;
  private final LogManager logger;
  private Set<Rule> active = Set.of();
  private final Set<Rule> pending = new LinkedHashSet<>();
  private long queries, coreSize, selectedSize, forgotten, interpolants, fallbacks, nanos;

  SymbolicConstraintPrecision(Solver pSolver, Configuration config, LogManager pLogger)
      throws InvalidConfigurationException {
    solver = pSolver;
    logger = pLogger;
    config.inject(this);
  }

  boolean enabled() {
    return constraintPrecision != Mode.OFF;
  }

  Set<Rule> snapshot() {
    return active;
  }

  int pendingCount() {
    return pending.size();
  }

  void install() {
    if (!pending.isEmpty()) {
      pending.addAll(active);
      active = Set.copyOf(pending);
      pending.clear();
    }
  }

  void retain(Set<BooleanFormula> input, Set<BooleanFormula> output) {
    for (var rule : active) {
      rule.retain(input, output);
    }
  }

  // Called only after exact replay proved a complete history UNSAT. The full encoding
  // includes heap, RF and order constraints, even though only data clauses are projected.
  boolean learn(SymbolicHistory exact, SymbolicHistory candidate, SymbolicHistorySolver checker)
      throws InterruptedException {
    long start = System.nanoTime();
    queries++;
    try {
      var missing = new LinkedHashSet<>(exact.data());
      missing.removeAll(candidate.data());
      if (missing.isEmpty()) {
        return false;
      }
      var full = new LinkedHashSet<>(checker.fullConstraints(exact));
      var core = new LinkedHashSet<>(solver.unsatCore(full));
      // Some solvers rewrite assertions. Only match original, independently checked clauses.
      if (!full.containsAll(core) || !solver.isUnsat(and(core))) {
        return false;
      }
      coreSize += core.size();
      if (constraintPrecision != Mode.CORE) {
        minimize(core);
      }
      selectedSize += core.size();
      logger.log(Level.FINE, "Selected exact replay core", core);
      missing.retainAll(core);
      if (missing.isEmpty()) {
        return false;
      }
      forgotten += missing.size();
      logger.log(Level.FINE, "Forgotten data in replay core", missing);
      if (constraintPrecision == Mode.INTERPOLATE) {
        core.removeAll(missing);
        var summary = interpolate(and(missing), and(core));
        if (summary != null) {
          logger.log(Level.FINE, "Verified constraint interpolant", summary);
          var rule = new Rule(missing, summary);
          if (!active.contains(rule)) {
            pending.add(rule);
            interpolants++;
            return true;
          }
        }
      }
      // Preserve each matching clause independently. If already installed, fall back
      // to the existing site strategy instead of repeating an unchanged precision.
      boolean progress = false;
      for (var clause : missing) {
        var rule = new Rule(Set.of(clause), clause);
        if (!active.contains(rule)) {
          pending.add(rule);
          progress = true;
        }
      }
      return progress;
    } catch (SolverException | UnsupportedOperationException failure) {
      logger.logDebugException(failure, "Core extraction failed, using causal site refinement");
      return false;
    } finally {
      nanos += System.nanoTime() - start;
    }
  }

  private BooleanFormula and(Set<BooleanFormula> clauses) {
    return solver.getFormulaManager().getBooleanFormulaManager().and(clauses);
  }

  /** Subset-minimal over the top-level assertions, with no minimum-cardinality claim. */
  void minimize(Set<BooleanFormula> core) throws SolverException, InterruptedException {
    for (var clause : List.copyOf(core)) {
      core.remove(clause);
      if (!solver.isUnsat(and(core))) {
        core.add(clause);
      }
    }
  }

  private @Nullable BooleanFormula interpolate(BooleanFormula a, BooleanFormula b)
      throws InterruptedException {
    try (var prover = solver.newProverEnvironmentWithInterpolation()) {
      var result = separator(prover, a, b);
      var bmgr = solver.getFormulaManager().getBooleanFormulaManager();
      // Check both obligations in the ordinary solver before using a summary on any path.
      if (result != null
          && !bmgr.isTrue(result)
          && !bmgr.isFalse(result)
          && solver.implies(a, result)
          && solver.isUnsat(bmgr.and(result, b))) {
        return result;
      }
    } catch (SolverException | UnsupportedOperationException failure) {
      logger.logDebugException(failure, "Interpolation failed, keeping the original clauses");
    }
    fallbacks++;
    return null;
  }

  private static <T> @Nullable BooleanFormula separator(
      InterpolatingProverEnvironment<T> prover, BooleanFormula a, BooleanFormula b)
      throws SolverException, InterruptedException {
    T left = prover.push(a);
    prover.push(b);
    return prover.isUnsat() ? prover.getInterpolant(List.of(left)) : null;
  }

  void printStatistics(PrintStream out) {
    if (enabled()) {
      out.println("Constraint precision:            " + constraintPrecision);
      out.println("Constraint replay queries:       " + queries);
      out.println("Core clauses before / after:     " + coreSize + " / " + selectedSize);
      out.println("Forgotten clauses in cores:      " + forgotten);
      out.println("Validated interpolants:          " + interpolants);
      out.println("Interpolation fallbacks:         " + fallbacks);
      out.println("Installed constraint rules:      " + active.size());
      out.printf(java.util.Locale.ROOT, "Constraint refinement time:      %.6fs%n", nanos / 1e9);
    }
  }
}

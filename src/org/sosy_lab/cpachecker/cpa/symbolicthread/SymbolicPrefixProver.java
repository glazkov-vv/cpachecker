// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.util.predicates.smt.Solver;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.ProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;

/**
 * Incremental prover for consecutive conjunctions in arbitrary exploration order.
 *
 * <p>Each stack frame owns disjoint conjuncts. Keep only the longest prefix contained in the
 * requested query, then assert the missing conjuncts. This also handles weakening, atomic
 * completion and jumps between unrelated histories without relying on CFA ancestry.
 */
final class SymbolicPrefixProver implements AutoCloseable {
  private final Solver solver;
  private final boolean useCores;
  private final int resetAfter;
  private final List<List<BooleanFormula>> frames = new ArrayList<>();
  private final Set<BooleanFormula> active = new HashSet<>();
  private @Nullable ProverEnvironment prover;
  private long sinceReset;
  private long checks, hits, retained, requested, pushes, pops, resets;

  SymbolicPrefixProver(Solver pSolver, boolean pUseCores, int pResetAfter) {
    solver = pSolver;
    useCores = pUseCores;
    resetAfter = pResetAfter;
  }

  private void push(List<BooleanFormula> delta) throws InterruptedException {
    if (delta.isEmpty()) {
      return;
    }
    prover.push();
    for (var clause : delta) {
      prover.addConstraint(clause);
    }
    frames.add(delta);
    active.addAll(delta);
    sinceReset += delta.size();
    pushes++;
  }

  boolean isUnsat(Set<BooleanFormula> query) throws SolverException, InterruptedException {
    if (prover != null && sinceReset >= resetAfter) {
      close();
      resets++;
    }
    if (prover == null) {
      prover =
          useCores
              ? solver.newProverEnvironment(ProverOptions.GENERATE_UNSAT_CORE)
              : solver.newProverEnvironment();
    }
    try {
      int keep = 0;
      while (keep < frames.size() && query.containsAll(frames.get(keep))) {
        keep++;
      }
      // Siblings may arrive without a separate query for their parent. Split the first
      // divergent frame so subsequent siblings can reuse its shared part.
      List<BooleanFormula> shared = List.of();
      if (keep < frames.size()) {
        shared = new ArrayList<>(frames.get(keep));
        shared.retainAll(query);
        while (frames.size() > keep) {
          prover.pop();
          for (var clause : frames.remove(frames.size() - 1)) {
            active.remove(clause);
          }
          pops++;
        }
      }
      checks++;
      requested += query.size();
      retained += active.size();
      if (!active.isEmpty()) {
        hits++;
      }
      push(shared);
      // Query clauses are unique. Preserve their order and store only new assertions.
      var delta = new ArrayList<BooleanFormula>(query.size() - active.size());
      if (query.size() != active.size()) {
        for (var clause : query) {
          if (!active.contains(clause)) {
            delta.add(clause);
          }
        }
      }
      push(delta);
      assert active.equals(query);
      return prover.isUnsat();
    } catch (InterruptedException | SolverException | RuntimeException e) {
      // A failure midway through a frame must never leak assertions into the next query.
      close();
      throw e;
    }
  }

  Set<BooleanFormula> core() {
    return Set.copyOf(prover.getUnsatCore());
  }

  long retainedClauses() {
    return retained;
  }

  void printStatistics(PrintStream out) {
    out.println("Prefix solver checks:            " + checks);
    out.println("Prefix checks reusing frames:    " + hits);
    out.println("Prefix clauses requested:        " + requested);
    out.println("Prefix clauses retained:         " + retained);
    out.println("Prefix clauses asserted:         " + (requested - retained));
    out.println("Prefix pushes:                   " + pushes);
    out.println("Prefix pops:                     " + pops);
    out.println("Prefix resets:                   " + resets);
  }

  @Override
  public void close() {
    if (prover != null) {
      prover.close();
      prover = null;
    }
    frames.clear();
    active.clear();
    sinceReset = 0;
  }
}

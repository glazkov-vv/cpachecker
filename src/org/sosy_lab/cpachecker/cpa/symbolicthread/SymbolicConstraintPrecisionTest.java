// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BooleanFormula;

public class SymbolicConstraintPrecisionTest extends SolverViewBasedTest0 {
  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  private Configuration mode(String name) throws Exception {
    return Configuration.builder()
        .copyFrom(config)
        .setOption("cpa.symbolicThread.constraintPrecision", name)
        .build();
  }

  @Test
  public void deletionLeavesAnIrreducibleContradiction() throws Exception {
    var p = new SymbolicConstraintPrecision(solver, mode("MINIMAL"), logger);
    var x = bmgrv.makeVariable("x");
    var y = bmgrv.makeVariable("y");
    var core = new LinkedHashSet<>(List.of(x, y, bmgrv.not(x), bmgrv.not(y)));
    p.minimize(core);
    assertThat(core).hasSize(2);
    assertThat(solver.isUnsat(bmgrv.and(core))).isTrue();
    for (var c : core) {
      var rest = new LinkedHashSet<>(core);
      rest.remove(c);
      assertThat(solver.isUnsat(bmgrv.and(rest))).isFalse();
    }
  }

  @Test
  public void constantSurvivesOnlyOnMatchingPathsAfterInstallation() throws Exception {
    var domain =
        new SymbolicPredicateDomain(
            solver,
            mode("MINIMAL"),
            logger,
            ShutdownNotifier.createDummy(),
            MachineModel.LINUX32,
            Optional.empty(),
            List.of());
    var bv = mgrv.getBitvectorFormulaManager();
    var w = bv.makeVariable(32, "w.stored");
    var one = bv.equal(w, bv.makeBitvector(32, 1));
    var zero = bv.equal(w, bv.makeBitvector(32, 0));
    var irrelevant = bmgrv.makeVariable("irrelevant");
    var h = new SymbolicHistory.Builder();
    h.data.addAll(Set.of(one, irrelevant));
    var input =
        new SymbolicThreadState(
            "T",
            CFANode.newDummyCFANode("main"),
            1,
            Map.of(),
            List.of(),
            Map.of(),
            Set.of(),
            List.of(),
            Set.of(),
            "",
            h.build(),
            null,
            false,
            false);
    var candidate = new SymbolicHistory.Builder(domain.project(input).history());
    candidate.data.add(zero);
    var abstractError = candidate.build();
    var exact = SymbolicPathTrace.recover(abstractError.trace()).history();
    try (var checker = new SymbolicHistorySolver(solver)) {
      assertThat(checker.validateRecoveredPath(exact)).isFalse();
      assertThat(domain.constraints.learn(exact, abstractError, checker)).isTrue();
      assertThat(domain.constraints.learn(exact, abstractError, checker)).isTrue();
      assertThat(domain.constraints.pendingCount()).isEqualTo(1);
      assertThat(domain.project(input).history().data()).isEmpty();
      domain.installPrecision();
      assertThat(domain.constraints.learn(exact, abstractError, checker)).isFalse();
    }
    var kept = domain.project(domain.project(input)).history();
    assertThat(kept.data()).containsExactly(one);
    assertThat(SymbolicPathTrace.recover(kept.trace()).history().data())
        .containsExactly(one, irrelevant);
    var other = input.withHistory(SymbolicHistory.empty().withData(Set.of(zero)));
    assertThat(domain.project(other).history().data()).isEmpty();
  }

  @Test
  public void interpolationEliminatesPrivateValueAndRequiresBothPremises() throws Exception {
    var p = new SymbolicConstraintPrecision(solver, mode("INTERPOLATE"), logger);
    var bv = mgrv.getBitvectorFormulaManager();
    var x = bv.makeVariable(32, "privateValue");
    var w = bv.makeVariable(32, "payload");
    var first = bv.equal(x, bv.makeBitvector(32, 1));
    var second = bv.equal(w, x);
    var guard = bv.equal(w, bv.makeBitvector(32, 0));
    var exact = SymbolicHistory.empty().withData(Set.of(first, second, guard));
    try (var checker = new SymbolicHistorySolver(solver)) {
      assertThat(p.learn(exact, exact.withData(Set.of(guard)), checker)).isTrue();
    }
    p.install();
    assertThat(p.snapshot()).hasSize(1);
    var result = new LinkedHashSet<BooleanFormula>();
    p.retain(Set.of(first), result);
    assertThat(result).containsExactly(first);
    result.clear();
    p.retain(Set.of(first, second), result);
    var summary = bmgrv.and(result);
    assertThat(mgrv.extractVariableNames(summary)).containsExactly("payload");
    assertThat(solver.implies(bmgrv.and(first, second), summary)).isTrue();
    assertThat(solver.isUnsat(bmgrv.and(summary, guard))).isTrue();
    result.clear();
    p.retain(Set.of(summary), result);
    assertThat(result).containsExactly(summary);
  }
}

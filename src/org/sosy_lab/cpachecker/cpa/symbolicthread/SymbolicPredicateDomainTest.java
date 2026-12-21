// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.nio.charset.StandardCharsets;
import java.util.Base64;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.cfa.types.c.CNumericTypes;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;

public class SymbolicPredicateDomainTest extends SolverViewBasedTest0 {
  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  private BitvectorFormula variable(String name) {
    return mgrv.getBitvectorFormulaManager().makeVariable(32, name);
  }

  private BitvectorFormula number(int n) {
    return mgrv.getBitvectorFormulaManager().makeBitvector(32, n);
  }

  private BitvectorFormula local(String name) {
    return variable(
        "stm.interface."
            + Base64.getUrlEncoder()
                .withoutPadding()
                .encodeToString(("L:main::" + name + ":32").getBytes(StandardCharsets.UTF_8)));
  }

  private BooleanFormula equal(BitvectorFormula a, BitvectorFormula b) {
    return mgrv.makeEqual(a, b);
  }

  private SymbolicPredicateDomain domain(BooleanFormula... predicates) throws Exception {
    return new SymbolicPredicateDomain(
        solver,
        config,
        logger,
        ShutdownNotifier.createDummy(),
        MachineModel.LINUX32,
        Optional.empty(),
        List.of(predicates));
  }

  private SymbolicThreadState state(
      CFANode node,
      int step,
      SymbolicHistory history,
      Map<String, SymbolicThreadState.Value> locals) {
    return new SymbolicThreadState(
        "A", node, step, locals, List.of(), Map.of(), Set.of(), List.of(), Set.of(), "", history,
        null, false, false);
  }

  private SymbolicThreadState.Value value(BitvectorFormula x) {
    return new SymbolicThreadState.Value(x, CNumericTypes.INT);
  }

  private BooleanFormula data(SymbolicThreadState state) {
    return bmgrv.and(state.history().data());
  }

  private void equivalent(BooleanFormula a, BooleanFormula b) throws Exception {
    assertThat(solver.isUnsat(bmgrv.xor(a, b))).isTrue();
  }

  @Test
  public void booleanAbstractionRetainsDisjunctionWithoutEntailedAtoms() throws Exception {
    var d = domain(equal(local("x"), number(0)), equal(local("y"), number(1)));
    var h = new SymbolicHistory.Builder();
    var x = variable("old.x");
    var y = variable("old.y");
    h.data.add(bmgrv.or(equal(x, number(0)), equal(y, number(1))));
    var projected =
        d.project(
            state(
                CFANode.newDummyCFANode("main"),
                1,
                h.build(),
                Map.of("main::x", value(x), "main::y", value(y))));
    var px = projected.locals().get("main::x").formula();
    var py = projected.locals().get("main::y").formula();
    equivalent(data(projected), bmgrv.or(equal(px, number(0)), equal(py, number(1))));
    assertThat(solver.isUnsat(bmgrv.and(data(projected), bmgrv.not(equal(px, number(0))))))
        .isFalse();
    assertThat(solver.isUnsat(bmgrv.and(data(projected), bmgrv.not(equal(py, number(1))))))
        .isFalse();
  }

  @Test
  public void equalPredicateValuationsCollapseDifferentConcreteValues() throws Exception {
    var less = mgrv.getBitvectorFormulaManager().lessThan(local("x"), number(10), true);
    var d = domain(less);
    var node = CFANode.newDummyCFANode("main");
    var a = d.project(state(node, 1, SymbolicHistory.empty(), Map.of("main::x", value(number(1)))));
    var c = d.project(state(node, 1, SymbolicHistory.empty(), Map.of("main::x", value(number(2)))));
    equivalent(data(a), data(c));
    assertThat(d.isLessOrEqual(a, c)).isTrue();
    assertThat(d.isLessOrEqual(c, a)).isTrue();
    assertThat(mgrv.extractVariableNames(data(a)))
        .containsExactlyElementsIn(mgrv.extractVariableNames(a.locals().get("main::x").formula()));
    var recoveredA = SymbolicPathTrace.recover(a.history().trace());
    var recoveredC = SymbolicPathTrace.recover(c.history().trace());
    assertThat(recoveredA.history()).isNotNull();
    assertThat(
            solver.isUnsat(
                bmgrv.and(
                    bmgrv.and(recoveredA.history().data()),
                    bmgrv.and(recoveredC.history().data()))))
        .isTrue();
  }

  @Test
  public void emptyPrecisionReallyForgetsAssignmentsAndRetiredLocals() throws Exception {
    var d = domain();
    var h = new SymbolicHistory.Builder();
    var x = variable("old.x");
    h.data.add(equal(x, number(123)));
    var projected =
        d.project(
            state(
                CFANode.newDummyCFANode("main"),
                1,
                h.build(),
                Map.of("main::x", value(x), "retired::dead", value(number(999)))));
    assertThat(projected.history().data()).isEmpty();
    assertThat(projected.locals().keySet()).containsExactly("main::x");
    assertThat(projected.locals().get("main::x").formula()).isNotEqualTo(x);
  }

  @Test
  public void coverageUsesImplicationAndDirectionMatters() throws Exception {
    var d = domain();
    var node = CFANode.newDummyCFANode("main");
    var x = variable("current");
    var zero = equal(x, number(0));
    var one = equal(x, number(1));
    var narrow = state(node, 1, SymbolicHistory.empty().withData(Set.of(zero)), Map.of());
    var broad = narrow.withHistory(narrow.history().withData(Set.of(bmgrv.or(zero, one))));
    assertThat(d.isLessOrEqual(narrow, broad)).isTrue();
    assertThat(d.isLessOrEqual(broad, narrow)).isFalse();
    var differentStep = state(node, 2, broad.history(), Map.of());
    assertThat(d.isLessOrEqual(narrow, differentStep)).isFalse();
  }

  @Test
  public void recoveryRestoresAliasChainAcrossTwoAbstractionCuts() throws Exception {
    var d = domain();
    var node = CFANode.newDummyCFANode("main");
    var first =
        d.project(state(node, 1, SymbolicHistory.empty(), Map.of("main::x", value(number(0)))));
    var plus =
        mgrv.getBitvectorFormulaManager().add(first.locals().get("main::x").formula(), number(1));
    var second = d.project(state(node, 2, first.history(), Map.of("main::x", value(plus))));
    var target = new SymbolicHistory.Builder(second.history());
    target.data.add(equal(second.locals().get("main::x").formula(), number(2)));
    var abstractError = target.build();
    assertThat(solver.isUnsat(bmgrv.and(abstractError.data()))).isFalse();
    var recovered = SymbolicPathTrace.recover(abstractError.trace());
    assertThat(recovered.history()).isNotNull();
    assertThat(solver.isUnsat(bmgrv.and(recovered.history().data()))).isTrue();
    assertThat(recovered.candidates()).isNotEmpty();
  }

  @Test
  public void projectionOverapproximatesAndKeepsRfStructure() throws Exception {
    var d = domain(equal(local("x"), number(0)));
    var h = new SymbolicHistory.Builder();
    var x = variable("read");
    var w = variable("write");
    h.event("B/0/1", "B", "write", null);
    h.event("A/0/1", "A", "read", null);
    h.writes.put("B/0/1", new SymbolicHistory.Access("B/0/1", "shared", w));
    h.reads.put(
        "A/0/1",
        new SymbolicHistory.Read(new SymbolicHistory.Access("A/0/1", "shared", x), "B/0/1"));
    h.data.add(equal(w, number(0)));
    var before = state(CFANode.newDummyCFANode("main"), 1, h.build(), Map.of("main::x", value(x)));
    var after = d.project(before);
    equivalent(data(after), equal(after.locals().get("main::x").formula(), number(0)));
    assertThat(after.history().reads()).isEqualTo(before.history().reads());
    assertThat(after.history().writes()).isEqualTo(before.history().writes());
    var recovered = SymbolicPathTrace.recover(after.history().trace());
    try (var exact = new SymbolicHistorySolver(solver)) {
      assertThat(
              solver.isUnsat(
                  bmgrv.and(
                      exact.formula(recovered.history()),
                      bmgrv.not(exact.formula(after.history())))))
          .isTrue();
    }
  }

  @Test
  public void abstractBranchesCanMixButErrorRecoveryRejectsTheCombination() {
    var a = new SymbolicHistory.Builder();
    var c = new SymbolicHistory.Builder();
    a.event("A/1/1", "A", "left branch", null);
    c.event("A/1/1", "A", "right branch", null);
    var joined = new SymbolicHistory.Builder(a.build());
    assertThat(joined.include(c.build())).isTrue();
    var recovered = SymbolicPathTrace.recover(joined.build().trace());
    assertThat(recovered.history()).isNull();
    assertThat(recovered.conflict()).isNotNull();
  }

  @Test
  public void effectCoverageCannotBorrowAnUnpublishedLocalConstraint() throws Exception {
    var d = domain();
    var x = variable("x");
    var node = CFANode.newDummyCFANode("main");
    var zero = equal(x, number(0));
    var local = state(node, 1, SymbolicHistory.empty().withData(Set.of(zero)), Map.of());
    var weak =
        SymbolicThreadModularState.emit(
            local,
            List.of(
                new SymbolicThreadModularState.Publication(
                    "x", new SymbolicThreadTransfer.Effect("A/1/1", SymbolicHistory.empty()))),
            null);
    var strong =
        SymbolicThreadModularState.emit(
            local,
            List.of(
                new SymbolicThreadModularState.Publication(
                    "x", new SymbolicThreadTransfer.Effect("A/1/1", local.history()))),
            null);
    assertThat(d.isLessOrEqual(weak, strong)).isFalse();
    assertThat(d.isLessOrEqual(strong, weak)).isTrue();
  }

  @Test
  public void selectedForeignWritePredicateSurvivesBeforeItsRead() throws Exception {
    var dummy = domain();
    var w = variable("foreign.write");
    var writeName = dummy.template("W:B/0/1:shared:32", w);
    var d = domain(equal(writeName, number(7)));
    var h = new SymbolicHistory.Builder();
    h.event("B/0/1", "B", "write", null);
    h.writes.put("B/0/1", new SymbolicHistory.Access("B/0/1", "shared", w));
    h.data.add(equal(w, number(7)));
    var after = d.project(state(CFANode.newDummyCFANode("main"), 1, h.build(), Map.of()));
    equivalent(data(after), equal(w, number(7)));
    // The full definition is not retained when its predicate is absent from precision.
    var forgotten = dummy.project(state(after.node(), 1, h.build(), Map.of()));
    assertThat(forgotten.history().data()).isEmpty();
  }

  @Test
  public void readModifyWriteSuggestsRelationBetweenSourceAndNewWrite() throws Exception {
    var d = domain();
    var h = new SymbolicHistory.Builder();
    var source = variable("source");
    var read = variable("read");
    var write = variable("updated");
    h.event("B/0/1", "B", "source write", null);
    h.event("A/0/1", "A", "read", null);
    h.event("A/0/2", "A", "updated write", "A/0/1");
    h.writes.put("B/0/1", new SymbolicHistory.Access("B/0/1", "x", source));
    h.writes.put("A/0/2", new SymbolicHistory.Access("A/0/2", "x", write));
    h.reads.put(
        "A/0/1", new SymbolicHistory.Read(new SymbolicHistory.Access("A/0/1", "x", read), "B/0/1"));
    h.data.add(equal(write, mgrv.getBitvectorFormulaManager().add(read, number(1))));
    var projected = d.project(state(CFANode.newDummyCFANode("main"), 1, h.build(), Map.of()));
    var expected =
        equal(
            d.template("W:A/0/2:x:32", write),
            mgrv.getBitvectorFormulaManager().add(d.template("W:B/0/1:x:32", source), number(1)));
    boolean found = false;
    for (String encoded : SymbolicPathTrace.recover(projected.history().trace()).candidates()) {
      var candidate =
          mgrv.parse(new String(Base64.getUrlDecoder().decode(encoded), StandardCharsets.UTF_8));
      found |= solver.isUnsat(bmgrv.xor(candidate, expected));
    }
    assertThat(found).isTrue();
  }

  @Test
  public void compoundReturnKeepsItsDefiningPredicateCandidate() throws Exception {
    var d = domain();
    var x = variable("x");
    var plus = mgrv.getBitvectorFormulaManager().add(x, number(1));
    var state =
        new SymbolicThreadState(
            "A",
            CFANode.newDummyCFANode("main"),
            1,
            Map.of("main::x", value(x)),
            List.of(),
            Map.of(),
            Set.of(),
            List.of(),
            Set.of(),
            "",
            SymbolicHistory.empty(),
            value(plus),
            false,
            false);
    var projected = d.project(state);
    var expected =
        equal(
            d.template("R:return:32", x),
            mgrv.getBitvectorFormulaManager().add(local("x"), number(1)));
    boolean found = false;
    for (String encoded : SymbolicPathTrace.recover(projected.history().trace()).candidates()) {
      var candidate =
          mgrv.parse(new String(Base64.getUrlDecoder().decode(encoded), StandardCharsets.UTF_8));
      found |= solver.isUnsat(bmgrv.xor(candidate, expected));
    }
    assertThat(found).isTrue();
  }

  @Test
  public void numericForwardCoarseningStillRejectsInfeasibleExactError() throws Exception {
    String previous = System.getProperty("symbolic.forwardChecks");
    System.setProperty("symbolic.forwardChecks", "data");
    try (var checker = new SymbolicHistorySolver(solver)) {
      var h = new SymbolicHistory.Builder();
      h.event("A/0/1", "A", "first", null);
      h.event("A/0/2", "A", "second", "A/0/1");
      h.order.add(new SymbolicHistory.Order("A/0/2", "A/0/1"));
      var history = h.build();
      assertThat(checker.feasible(history)).isTrue();
      var recovered = SymbolicPathTrace.recover(history.trace());
      assertThat(checker.validateRecoveredPath(recovered.history())).isFalse();
    } finally {
      if (previous == null) {
        System.clearProperty("symbolic.forwardChecks");
      } else {
        System.setProperty("symbolic.forwardChecks", previous);
      }
    }
  }

  @Test
  public void valueQueryProjectionKeepsConstantReadConstraints() throws Exception {
    var h = new SymbolicHistory.Builder();
    var w = variable("write");
    h.writes.put("W", new SymbolicHistory.Access("W", "x", w));
    h.reads.put(
        "R", new SymbolicHistory.Read(new SymbolicHistory.Access("R", "x", number(0)), "W"));
    h.data.add(equal(w, number(1)));
    try (var checker = new SymbolicHistorySolver(solver)) {
      assertThat(solver.isUnsat(checker.projectedValueFormula(h.build()))).isTrue();
    }
  }

  @Test
  public void valueQueryProjectionPreservesContradictoryLiveRead() throws Exception {
    var h = new SymbolicHistory.Builder();
    var w = variable("write");
    var r = variable("read");
    h.writes.put("W", new SymbolicHistory.Access("W", "x", w));
    h.reads.put("R", new SymbolicHistory.Read(new SymbolicHistory.Access("R", "x", r), "W"));
    h.data.add(equal(w, number(1)));
    h.data.add(equal(r, number(2)));
    try (var checker = new SymbolicHistorySolver(solver)) {
      assertThat(solver.isUnsat(checker.projectedValueFormula(h.build()))).isTrue();
    }
  }

  @Test
  public void valueQueryProjectionIgnoresDeadReadAliasesAndOccurrenceNames() throws Exception {
    var a = new SymbolicHistory.Builder();
    var c = new SymbolicHistory.Builder();
    var x = variable("one.write");
    var y = variable("other.write");
    a.writes.put("W", new SymbolicHistory.Access("W", "x", x));
    c.writes.put("W", new SymbolicHistory.Access("W", "x", y));
    a.data.add(equal(x, number(7)));
    c.data.add(equal(y, number(7)));
    c.reads.put(
        "R",
        new SymbolicHistory.Read(
            new SymbolicHistory.Access("R", "x", variable("unused.read")), "W"));
    try (var checker = new SymbolicHistorySolver(solver)) {
      assertThat(checker.projectedValueFormula(a.build()))
          .isEqualTo(checker.projectedValueFormula(c.build()));
    }
  }

  @Test
  public void unchangedValuesReuseSummaryAcrossSsaCuts() throws Exception {
    org.junit.Assume.assumeTrue(
        Boolean.parseBoolean(System.getProperty("symbolic.predicateCanonical", "true")));
    var d = domain(equal(local("x"), number(0)));
    var a =
        d.project(
            state(
                CFANode.newDummyCFANode("main"),
                1,
                SymbolicHistory.empty(),
                Map.of("main::x", value(number(0)))));
    var c = d.project(state(CFANode.newDummyCFANode("main"), 2, a.history(), a.locals()));
    equivalent(data(c), equal(c.locals().get("main::x").formula(), number(0)));
    assertThat(d.summaryCacheHits()).isAtLeast(1L);
  }

  @Test
  public void copyAliasEliminationKeepsEqualityOfTwoCurrentLocals() throws Exception {
    var d = domain(equal(local("x"), local("y")));
    var old = variable("old.shared");
    var a =
        d.project(
            state(
                CFANode.newDummyCFANode("main"),
                1,
                SymbolicHistory.empty(),
                Map.of("main::x", value(old), "main::y", value(old))));
    equivalent(
        data(a), equal(a.locals().get("main::x").formula(), a.locals().get("main::y").formula()));
  }

  @Test
  public void precisionAdjustmentUpdatesPublicationWithLocalSummary() throws Exception {
    var d = domain();
    var x = variable("old.x");
    var h = new SymbolicHistory.Builder();
    h.event("A/0/1", "A", "write", null);
    h.writes.put("A/0/1", new SymbolicHistory.Access("A/0/1", "shared", x));
    h.data.add(equal(x, number(7)));
    var local = state(CFANode.newDummyCFANode("main"), 1, h.build(), Map.of("main::x", value(x)));
    var emitted =
        SymbolicThreadModularState.emit(
            local,
            List.of(
                new SymbolicThreadModularState.Publication(
                    "shared", new SymbolicThreadTransfer.Effect("A/0/1", local.history()))),
            null);
    var op =
        d.precisionAdjustment(
            org.sosy_lab.cpachecker.core.defaults.StaticPrecisionAdjustment.getInstance());
    var result =
        (SymbolicThreadModularState)
            op.prec(emitted, d.initialPrecision(), null, a -> a, emitted)
                .orElseThrow()
                .abstractState();
    assertThat(result.local().history().data()).isEmpty();
    assertThat(result.publications().get(0).effect().history()).isEqualTo(result.local().history());
    var exact = SymbolicPathTrace.recover(result.publications().get(0).effect().history().trace());
    assertThat(exact.history()).isNotNull();
    assertThat(
            solver.isUnsat(
                bmgrv.and(bmgrv.and(exact.history().data()), bmgrv.not(equal(x, number(7))))))
        .isTrue();
    var resumed = SymbolicThreadModularState.run(result.local());
    assertThat(
            op.prec(resumed, d.initialPrecision(), null, a -> a, resumed)
                .orElseThrow()
                .abstractState())
        .isSameInstanceAs(resumed);
  }

  @Test
  public void changedPrecisionIsAppliedToPreviouslyAdjustedState() throws Exception {
    var d = domain(equal(local("x"), number(0)));
    var before =
        state(
            CFANode.newDummyCFANode("main"),
            1,
            SymbolicHistory.empty(),
            Map.of("main::x", value(number(0))));
    var op =
        d.precisionAdjustment(
            org.sosy_lab.cpachecker.core.defaults.StaticPrecisionAdjustment.getInstance());
    var first =
        (SymbolicThreadState)
            op.prec(before, d.initialPrecision(), null, a -> a, before)
                .orElseThrow()
                .abstractState();
    assertThat(first.history().data()).isNotEmpty();
    var empty =
        new org.sosy_lab.cpachecker.core.defaults.formula.FormulaPrecision(
            org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction.Mode.BOOLEAN,
            Set.of());
    var second =
        (SymbolicThreadState)
            op.prec(first, empty, null, a -> a, first).orElseThrow().abstractState();
    assertThat(second.history().data()).isEmpty();
  }
}

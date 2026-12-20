// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.cpachecker.cfa.ast.FileLocation;
import org.sosy_lab.cpachecker.cfa.model.BlankEdge;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Access;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Order;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Read;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistoryAbstraction.Mode;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Pending;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadTransfer.Effect;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BitvectorFormula;

public class SymbolicHistoryAbstractionTest extends SolverViewBasedTest0 {
  private static final String W0 = "B/0/1",
      W1 = "B/1/1",
      R = "A/0/1",
      DEAD = "A/1/0",
      LAST = "A/2/0";

  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  private BitvectorFormula number(int n) {
    return mgrv.getBitvectorFormulaManager().makeBitvector(32, n);
  }

  private BitvectorFormula variable(String name) {
    return mgrv.getBitvectorFormulaManager().makeVariable(32, name);
  }

  private SymbolicHistory history(String source) {
    var h = new SymbolicHistory.Builder();
    h.event(W0, "B", "write 0", null);
    h.event(W1, "B", "write 1", W0);
    h.writes.put(W0, new Access(W0, "x", number(0)));
    h.writes.put(W1, new Access(W1, "x", number(1)));
    h.event(R, "A", "read", null);
    h.reads.put(R, new Read(new Access(R, "x", variable("read")), source));
    h.event(DEAD, "A", "old control", R);
    h.event(LAST, "A", "frontier", DEAD);
    return h.build();
  }

  private SymbolicThreadState state(CFANode node, SymbolicHistory h) {
    return new SymbolicThreadState(
        "A", node, 3, Map.of(), List.of(), Map.of(), Set.of(), List.of(), Set.of(), LAST, h, null,
        false, false);
  }

  private SymbolicHistoryAbstraction projection(String... sites) {
    var tracked = Set.of(sites);
    return new SymbolicHistoryAbstraction(Mode.PRECISION, tracked::contains);
  }

  private SymbolicPredicateDomain domain() throws Exception {
    return new SymbolicPredicateDomain(
        solver,
        config,
        logger,
        ShutdownNotifier.createDummy(),
        MachineModel.LINUX32,
        Optional.empty(),
        List.of());
  }

  @Test
  public void forgottenReadSourcesReallyBecomeCoverable() throws Exception {
    var node = CFANode.newDummyCFANode("main");
    var a = state(node, history(W0));
    var b = state(node, history(W1));
    var d = domain();
    assertThat(d.isLessOrEqual(a, b)).isFalse();
    var p = projection();
    var pa = a.withHistory(p.project(a));
    var pb = b.withHistory(p.project(b));
    assertThat(pa.history().reads()).isEmpty();
    assertThat(pa.history().order()).isEmpty();
    assertThat(pa.history().events()).doesNotContainKey(DEAD);
    assertThat(pa.history().events()).doesNotContainKey(R);
    assertThat(pa.history().events()).containsKey(LAST);
    assertThat(d.isLessOrEqual(pa, pb)).isTrue();
    assertThat(d.isLessOrEqual(pb, pa)).isTrue();
    assertThat(pa.history().trace()).isSameInstanceAs(a.history().trace());
  }

  @Test
  public void requestedReadSourceStillDistinguishesStates() throws Exception {
    var node = CFANode.newDummyCFANode("main");
    var a = state(node, history(W0));
    var b = state(node, history(W1));
    var p = projection(R);
    assertThat(domain().isLessOrEqual(a.withHistory(p.project(a)), b.withHistory(p.project(b))))
        .isFalse();
    assertThat(p.project(a).reads()).containsKey(R);
  }

  @Test
  public void everyPossibleLocalReadSourceIsPreserved() {
    var s = state(CFANode.newDummyCFANode("main"), history(W0));
    var p = projection().project(s);
    assertThat(p.writes()).isEqualTo(s.history().writes());
    var edge = new BlankEdge("", FileLocation.DUMMY, s.node(), s.node(), "read");
    var execution =
        new SymbolicThreadExecution(
            s, edge, 0, s.withHistory(p), List.of(), Set.of(), Set.of(), null, 0, 0);
    var pending = new Pending(execution, "x", new Access("A/3/1", "x", variable("next")));
    assertThat(SymbolicThreadTransfer.localSources(pending).stream().map(Effect::event).toList())
        .containsExactly(W0, W1);
  }

  @Test
  public void projectionWeakensTheFullEncodingAndRecoveryRestoresIt() throws Exception {
    var original = history(W0);
    var s = state(CFANode.newDummyCFANode("main"), original);
    var p = projection().project(s);
    try (var checker = new SymbolicHistorySolver(solver)) {
      var exact = checker.formula(original);
      var coarse = checker.formula(p);
      assertThat(solver.isUnsat(bmgrv.and(exact, bmgrv.not(coarse)))).isTrue();
      var recovered = SymbolicPathTrace.recover(p.trace());
      assertThat(recovered.history()).isNotNull();
      assertThat(solver.isUnsat(bmgrv.xor(exact, checker.formula(recovered.history())))).isTrue();
    }
  }

  @Test
  public void requestedOrderingSurvivesAndAllTrackedRestoresTheHistory() {
    var h = history(W0);
    var s = state(CFANode.newDummyCFANode("main"), h);
    assertThat(projection(W0, W1).project(s).order()).containsExactly(new Order(W0, W1));
    assertThat(new SymbolicHistoryAbstraction(Mode.PRECISION, h.events()::containsKey).project(s))
        .isEqualTo(h);
    assertThat(new SymbolicHistoryAbstraction(Mode.NONE, id -> false).project(s))
        .isSameInstanceAs(h);
  }

  @Test
  public void numericConstraintsRemainRelevantToCoverage() throws Exception {
    var h = history(W0);
    var x = variable("current");
    var node = CFANode.newDummyCFANode("main");
    var a = state(node, h.withData(Set.of(mgrv.makeEqual(x, number(0)))));
    var b = state(node, h.withData(Set.of(mgrv.makeEqual(x, number(1)))));
    var p = projection();
    assertThat(domain().isLessOrEqual(a.withHistory(p.project(a)), b.withHistory(p.project(b))))
        .isFalse();
  }

  @Test
  public void synchronizationAndUnpublishedWritesStayOperational() {
    var h = new SymbolicHistory.Builder(history(W0));
    h.event("A/2/1", "A", "atomic begin", LAST);
    h.atomicEnds.put("A/2/1", "");
    h.event("C/0/1", "C", "inherited begin", null);
    h.atomicEnds.put("C/0/1", "");
    var s =
        new SymbolicThreadState(
            "A",
            CFANode.newDummyCFANode("main"),
            3,
            Map.of(),
            List.of(),
            Map.of(),
            Set.of("mutex:m"),
            List.of("A/2/1"),
            Set.of(W0),
            "A/2/1",
            h.build(),
            null,
            false,
            false);
    var p = projection().project(s);
    assertThat(p.atomicEnds()).isEqualTo(s.history().atomicEnds());
    assertThat(p.events())
        .containsAtLeast("A/2/1", h.events.get("A/2/1"), "C/0/1", h.events.get("C/0/1"));
    assertThat(p.writes()).containsKey(W0);
  }

  @Test
  public void forgottenConflictDoesNotBlockApplyButExactRecoveryRejectsIt() {
    var node = CFANode.newDummyCFANode("main");
    var a = state(node, history(W0));
    var b = state(node, history(W1));
    var p = projection();
    var pa = p.project(a);
    var pb = p.project(b);
    var edge = new BlankEdge("", FileLocation.DUMMY, node, node, "read");
    var next = new SymbolicHistory.Builder(pa);
    next.event("A/3/1", "A", "new read", LAST);
    var execution =
        new SymbolicThreadExecution(
            a.withHistory(pa),
            edge,
            0,
            a.withHistory(next.build()),
            List.of(),
            Set.of(),
            Set.of(),
            null,
            0,
            0);
    var pending = new Pending(execution, "x", new Access("A/3/1", "x", variable("next")));
    var combined = SymbolicThreadApplyOperator.compatible(pending, new Effect(W1, pb), mgrv);
    assertThat(combined).isNotNull();
    assertThat(SymbolicPathTrace.recover(combined.trace()).history()).isNull();
  }

  @Test
  public void precisionAdjustmentProjectsThePublicationAndItsOwnerTogether() throws Exception {
    String old = System.getProperty("symbolic.historyAbstraction");
    System.setProperty("symbolic.historyAbstraction", "precision");
    try {
      var d = domain();
      var s = state(CFANode.newDummyCFANode("main"), history(W0));
      var emitted =
          SymbolicThreadModularState.emit(
              s,
              List.of(new SymbolicThreadModularState.Publication("x", new Effect(W1, s.history()))),
              null);
      var op =
          d.precisionAdjustment(
              org.sosy_lab.cpachecker.core.defaults.StaticPrecisionAdjustment.getInstance());
      var result =
          (SymbolicThreadModularState)
              op.prec(emitted, d.initialPrecision(), null, a -> a, emitted)
                  .orElseThrow()
                  .abstractState();
      assertThat(result.local().history().reads()).isEmpty();
      assertThat(result.local().history().order()).isEmpty();
      assertThat(result.publications().get(0).effect().history())
          .isEqualTo(result.local().history());
      assertThat(SymbolicPathTrace.recover(result.local().history().trace()).history().reads())
          .containsKey(R);
    } finally {
      if (old == null) {
        System.clearProperty("symbolic.historyAbstraction");
      } else {
        System.setProperty("symbolic.historyAbstraction", old);
      }
    }
  }

  @Test
  public void refinementRequestsHistorySitesForStructurallyValidSpuriousPath() throws Exception {
    String old = System.getProperty("symbolic.historyAbstraction");
    String output = System.getProperty("symbolic.refinementOutput");
    var file = java.nio.file.Files.createTempFile("history-precision-", ".txt");
    System.setProperty("symbolic.historyAbstraction", "precision");
    System.setProperty("symbolic.refinementOutput", file.toString());
    try {
      var h = new SymbolicHistory.Builder(history(W0));
      h.steps.put("A/0", 1042);
      h.data.add(bmgrv.makeFalse());
      var recovered = SymbolicPathTrace.recover(h.build().trace());
      assertThat(recovered.history()).isNotNull();
      assertThat(domain().refine(recovered)).isGreaterThan(0);
      assertThat(java.nio.file.Files.readAllLines(file)).contains("1042");
    } finally {
      if (old == null) {
        System.clearProperty("symbolic.historyAbstraction");
      } else {
        System.setProperty("symbolic.historyAbstraction", old);
      }
      if (output == null) {
        System.clearProperty("symbolic.refinementOutput");
      } else {
        System.setProperty("symbolic.refinementOutput", output);
      }
      java.nio.file.Files.deleteIfExists(file);
    }
  }
}

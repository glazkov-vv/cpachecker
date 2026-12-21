// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.util.List;
import java.util.Map;
import java.util.Set;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.types.c.CNumericTypes;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BitvectorFormula;

@RunWith(Parameterized.class)
public class SymbolicStatePruningTest extends SolverViewBasedTest0 {
  private final Solvers backend;

  @Parameters(name = "{0}")
  public static Object[] backends() {
    return new Object[] {Solvers.MATHSAT5, Solvers.SMTINTERPOL};
  }

  public SymbolicStatePruningTest(Solvers pBackend) {
    backend = pBackend;
  }

  @Override
  protected Solvers solverToUse() {
    return backend;
  }

  private BitvectorFormula value(String name) {
    return mgrv.getBitvectorFormulaManager().makeVariable(32, name);
  }

  private BitvectorFormula number(int n) {
    return mgrv.getBitvectorFormulaManager().makeBitvector(32, n);
  }

  private SymbolicThreadState state(
      SymbolicHistory h, Map<String, SymbolicThreadState.Value> locals) {
    return new SymbolicThreadState(
        "main",
        CFANode.newDummyCFANode("main"),
        4,
        locals,
        List.of(),
        Map.of(),
        Set.of(),
        List.of(),
        Set.of(),
        "r",
        h,
        null,
        false,
        false);
  }

  private SymbolicHistory history(String source, int secondValue) {
    var h = new SymbolicHistory.Builder();
    h.event("w0", "A", "write", null);
    h.event("w1", "B", "write", null);
    h.event("r", "main", "read", null);
    h.writes.put("w0", new SymbolicHistory.Access("w0", "x", number(0)));
    h.writes.put("w1", new SymbolicHistory.Access("w1", "x", number(secondValue)));
    h.reads.put(
        "r",
        new SymbolicHistory.Read(new SymbolicHistory.Access("r", "x", value("r.value")), source));
    h.data.add(mgrv.makeEqual(value("local"), value("r.value")));
    h.data.add(mgrv.makeEqual(value("unused"), number(9)));
    return h.build();
  }

  @Test
  public void projectionIsAFormulaOverapproximation() throws Exception {
    var before =
        state(
            history("w0", 1),
            Map.of("main::v", new SymbolicThreadState.Value(value("local"), CNumericTypes.INT)));
    var after = new SymbolicStatePruning(mgrv).project(before);
    try (var exact = new SymbolicHistorySolver(solver)) {
      assertThat(
              solver.isUnsat(
                  bmgrv.and(
                      exact.formula(before.history()), bmgrv.not(exact.formula(after.history())))))
          .isTrue();
    }
    assertThat(after.node()).isEqualTo(before.node());
    assertThat(after.step()).isEqualTo(before.step());
    assertThat(after.history().writes()).isEqualTo(before.history().writes());
    assertThat(after.history().order()).isEqualTo(before.history().order());
  }

  @Test
  public void equalValueSourceAlternativesMergeInRfMode() {
    var before = state(history("w0", 0), Map.of());
    var other = before.withHistory(history("w1", 0));
    var pruning = new SymbolicStatePruning(mgrv);
    boolean equal = pruning.project(before).equals(pruning.project(other));
    assertThat(equal).isEqualTo(SymbolicStatePruning.MODE.equals("rf-values"));
  }

  @Test
  public void differentReadValuesAreStillDistinguished() {
    var before = state(history("w0", 1), Map.of());
    var other = before.withHistory(history("w1", 1));
    var pruning = new SymbolicStatePruning(mgrv);
    assertThat(pruning.project(before)).isNotEqualTo(pruning.project(other));
  }

  @Test
  public void slicingRetainsDependenciesAndForgetsRetiredLocals() {
    var h = new SymbolicHistory.Builder();
    var a = mgrv.makeEqual(value("a"), number(1));
    var b = mgrv.makeEqual(value("b"), value("a"));
    var dead = mgrv.makeEqual(value("dead"), number(42));
    h.data.addAll(List.of(a, b, dead));
    var before =
        state(
            h.build(),
            Map.of(
                "main::b",
                new SymbolicThreadState.Value(value("b"), CNumericTypes.INT),
                "returned_callee::dead",
                new SymbolicThreadState.Value(value("dead"), CNumericTypes.INT)));
    var after = new SymbolicStatePruning(mgrv).project(before);
    if (SymbolicStatePruning.MODE.equals("slice")) {
      assertThat(after.locals()).containsExactly("main::b", before.locals().get("main::b"));
      assertThat(after.history().data()).containsExactly(a, b);
    } else {
      assertThat(after.locals()).isEqualTo(before.locals());
    }
  }

  @Test
  public void controlPruningIsConsistentEvenBeforePublication() {
    var a = new SymbolicHistory.Builder();
    var b = new SymbolicHistory.Builder();
    a.event("e", "A", "then", null);
    b.event("e", "A", "else", null);
    a.steps.put("A/0", 1);
    b.steps.put("A/0", 2);
    assertThat(a.build().equals(b.build())).isEqualTo(SymbolicStatePruning.CONTROL);
    assertThat(new SymbolicHistory.Builder(a.build()).include(b.build()))
        .isEqualTo(SymbolicStatePruning.CONTROL);
  }

  @Test
  public void interfaceProjectionPreservesPathsThroughDeletedControlEvents() throws Exception {
    var h = new SymbolicHistory.Builder();
    h.event("main/0/1", "main", "write", null);
    h.event("main/1/0", "main", "local", "main/0/1");
    h.event("main/2/0", "main", "local", "main/1/0");
    h.event("main/3/1", "main", "read", "main/2/0");
    h.writes.put("main/0/1", new SymbolicHistory.Access("main/0/1", "x", number(0)));
    h.reads.put(
        "main/3/1",
        new SymbolicHistory.Read(
            new SymbolicHistory.Access("main/3/1", "x", value("r.value")), "main/0/1"));
    var before = state(h.build(), Map.of());
    // The test state's generic last marker is absent here; use the actual last event.
    before =
        new SymbolicThreadState(
            before.actor(),
            before.node(),
            before.step(),
            before.locals(),
            before.stack(),
            before.handles(),
            before.heldLocks(),
            before.atomicStack(),
            before.pendingWrites(),
            "main/3/1",
            before.history(),
            null,
            false,
            false);
    var after = new SymbolicStatePruning(mgrv).project(before);
    if (SymbolicStatePruning.MODE.equals("interface")) {
      assertThat(after.history().events()).hasSize(2);
      assertThat(after.history().order())
          .containsExactly(new SymbolicHistory.Order("main/0/1", "main/3/1"));
    }
    try (var exact = new SymbolicHistorySolver(solver)) {
      assertThat(
              solver.isUnsat(
                  bmgrv.and(
                      exact.formula(before.history()), bmgrv.not(exact.formula(after.history())))))
          .isTrue();
    }
  }

  @Test
  public void errorPathRecoveryRestoresDiscardedFacts() throws Exception {
    if (!SymbolicStatePruning.enabled()) {
      return;
    }
    var before =
        state(
            history("w0", 1),
            Map.of("main::v", new SymbolicThreadState.Value(value("local"), CNumericTypes.INT)));
    var after = new SymbolicStatePruning(mgrv).project(before);
    var recovered = SymbolicPathTrace.recover(after.history().trace());
    assertThat(recovered.conflict()).isNull();
    assertThat(recovered.history()).isNotNull();
    assertThat(recovered.history().reads()).isEqualTo(before.history().reads());
    try (var exact = new SymbolicHistorySolver(solver)) {
      var a = exact.formula(before.history());
      var b = exact.formula(recovered.history());
      assertThat(solver.isUnsat(bmgrv.xor(a, b))).isTrue();
    }
  }

  @Test
  public void recoveryIncludesConflictingProducerBranchInsteadOfSilentlyPickingOne() {
    if (!SymbolicStatePruning.CONTROL) {
      return;
    }
    var a = new SymbolicHistory.Builder();
    var b = new SymbolicHistory.Builder();
    a.steps.put("A/0", 1);
    b.steps.put("A/0", 2);
    a.event("A/0/0", "A", "then", null);
    b.event("A/0/0", "A", "else", null);
    var composed = new SymbolicHistory.Builder(a.build());
    assertThat(composed.include(b.build())).isTrue();
    var recovered = SymbolicPathTrace.recover(composed.build().trace());
    assertThat(recovered.history()).isNull();
    assertThat(recovered.sites()).containsExactly(1, 2);
  }
}

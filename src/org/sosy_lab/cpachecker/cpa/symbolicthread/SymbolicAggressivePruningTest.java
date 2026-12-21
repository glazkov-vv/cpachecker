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
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BitvectorFormula;

@RunWith(Parameterized.class)
public class SymbolicAggressivePruningTest extends SolverViewBasedTest0 {
  private final Solvers backend;

  @Parameters(name = "{0}")
  public static Object[] backends() {
    return new Object[] {Solvers.MATHSAT5, Solvers.SMTINTERPOL};
  }

  public SymbolicAggressivePruningTest(Solvers pBackend) {
    backend = pBackend;
  }

  @Override
  protected Solvers solverToUse() {
    return backend;
  }

  private BitvectorFormula value(String id) {
    return mgrv.getBitvectorFormulaManager().makeVariable(32, "stm.value." + id);
  }

  private BitvectorFormula number(int n) {
    return mgrv.getBitvectorFormulaManager().makeBitvector(32, n);
  }

  private SymbolicThreadState state(SymbolicHistory h) {
    return new SymbolicThreadState(
        "A",
        CFANode.newDummyCFANode("main"),
        11,
        Map.of(),
        List.of(),
        Map.of(),
        Set.of(),
        List.of(),
        Set.of(),
        "A/10/0",
        h,
        null,
        false,
        false);
  }

  @Test
  public void onlyDataChangesAndProjectionOverapproximates() throws Exception {
    var h = new SymbolicHistory.Builder();
    h.event("A/0/1", "A", "write", null);
    h.event("A/10/0", "A", "current", "A/0/1");
    h.steps.put("A/0", 1);
    h.writes.put("A/0/1", new SymbolicHistory.Access("A/0/1", "x", number(0)));
    var a = mgrv.makeEqual(value("A/0.local.a"), number(1));
    var b = mgrv.makeEqual(value("A/10.local.b"), number(2));
    h.data.add(bmgrv.and(a, bmgrv.or(b, bmgrv.not(a))));
    var before = state(h.build());
    var after = new SymbolicStatePruning(mgrv).project(before);
    assertThat(after.history().events()).isEqualTo(before.history().events());
    assertThat(after.history().order()).isEqualTo(before.history().order());
    assertThat(after.history().reads()).isEqualTo(before.history().reads());
    assertThat(after.history().writes()).isEqualTo(before.history().writes());
    assertThat(after.history().steps()).isEqualTo(before.history().steps());
    try (var exact = new SymbolicHistorySolver(solver)) {
      assertThat(
              solver.isUnsat(
                  bmgrv.and(
                      exact.formula(before.history()), bmgrv.not(exact.formula(after.history())))))
          .isTrue();
    }
  }

  @Test
  public void forgottenWriteValueIsRecoveredOnlyFromItsTrace() throws Exception {
    if (!SymbolicStatePruning.MODE.equals("value-all")) {
      return;
    }
    var pruning = new SymbolicStatePruning(mgrv);
    var h = new SymbolicHistory.Builder();
    h.event("A/0/1", "A", "write zero", null);
    h.writes.put(
        "A/0/1",
        new SymbolicHistory.Access("A/0/1", "x", pruning.writeValue(h, "A/0/1", number(0))));
    var projected = pruning.project(state(h.build()));
    assertThat(projected.history().data()).isEmpty();
    var error = new SymbolicHistory.Builder(projected.history());
    error.event("B/0/1", "B", "read", null);
    var read = value("B/0/1");
    error.reads.put(
        "B/0/1", new SymbolicHistory.Read(new SymbolicHistory.Access("B/0/1", "x", read), "A/0/1"));
    error.data.add(mgrv.makeEqual(read, number(1)));
    var abstractError = error.build();
    var recovered = SymbolicPathTrace.recover(abstractError.trace());
    assertThat(recovered.history()).isNotNull();
    try (var exact = new SymbolicHistorySolver(solver)) {
      assertThat(solver.isUnsat(exact.formula(abstractError))).isFalse();
      assertThat(solver.isUnsat(exact.formula(recovered.history()))).isTrue();
    }
  }

  @Test
  public void canonicalWritePayloadsKeepDifferentDefinitionsInTheTrace() throws Exception {
    if (!SymbolicStatePruning.SYMBOLIC_WRITES) {
      return;
    }
    var pruning = new SymbolicStatePruning(mgrv);
    var a = new SymbolicHistory.Builder();
    var b = new SymbolicHistory.Builder();
    var av = pruning.writeValue(a, "A/0/1", number(0));
    var bv = pruning.writeValue(b, "A/0/1", number(1));
    assertThat(av).isEqualTo(bv);
    var joined = new SymbolicHistory.Builder(pruning.project(state(a.build())).history());
    assertThat(joined.include(pruning.project(state(b.build())).history())).isTrue();
    var recovered = SymbolicPathTrace.recover(joined.build().trace());
    assertThat(recovered.history()).isNotNull();
    try (var exact = new SymbolicHistorySolver(solver)) {
      assertThat(solver.isUnsat(exact.formula(recovered.history()))).isTrue();
    }
  }

  @Test
  public void randomSelectionIsStableAndDoesNotEraseClockConstraints() {
    if (!SymbolicStatePruning.MODE.endsWith("random")) {
      return;
    }
    var h = new SymbolicHistory.Builder();
    for (int i = 0; i < 80; i++) {
      h.data.add(mgrv.makeEqual(value("A/" + i + ".local.x"), number(i)));
    }
    var clock = mgrv.getIntegerFormulaManager().makeVariable("stm.clock.A/0/1");
    var ordering =
        mgrv.getIntegerFormulaManager()
            .greaterThan(clock, mgrv.getIntegerFormulaManager().makeNumber(0));
    h.data.add(ordering);
    var before = state(h.build());
    var one = new SymbolicStatePruning(mgrv).project(before);
    var two = new SymbolicStatePruning(mgrv).project(before);
    assertThat(one.history()).isEqualTo(two.history());
    assertThat(one.history().data()).contains(ordering);
    int percent = Integer.getInteger("symbolic.dropPercent", 90);
    if (percent == 100) {
      assertThat(one.history().data()).containsExactly(ordering);
    }
    if (percent == 0) {
      assertThat(one.history().data()).isEqualTo(before.history().data());
    }
  }

  @Test
  public void ageUsesTheDefiningActorsOwnFrontier() {
    if (!SymbolicStatePruning.MODE.endsWith("age")) {
      return;
    }
    var h = new SymbolicHistory.Builder();
    h.event("A/10/0", "A", "current A", null);
    h.event("B/100/0", "B", "current B", null);
    var old = mgrv.makeEqual(value("A/0.local.old"), number(1));
    var recent = mgrv.makeEqual(value("A/10.local.recent"), number(1));
    h.data.addAll(List.of(old, recent));
    var after = new SymbolicStatePruning(mgrv).project(state(h.build()));
    int window = Integer.getInteger("symbolic.dataWindow", 4);
    if (window <= 10) {
      assertThat(after.history().data()).doesNotContain(old);
    }
    if (window > 0) {
      assertThat(after.history().data()).contains(recent);
    }
  }

  @Test
  public void refinedSitesKeepTheirValueBindings() {
    if (!SymbolicPathPrecision.site(7)) {
      return;
    }
    SymbolicPathPrecision.step("P/0", 7);
    var h = new SymbolicHistory.Builder();
    h.event("P/100/0", "P", "much later", null);
    var binding = mgrv.makeEqual(value("P/0/1.stored"), number(7));
    h.data.add(binding);
    assertThat(new SymbolicStatePruning(mgrv).project(state(h.build())).history().data())
        .contains(binding);
  }

  @Test
  public void differentWriteTypesAtOneSlotHaveDistinctSymbols() {
    if (!SymbolicStatePruning.SYMBOLIC_WRITES) {
      return;
    }
    var pruning = new SymbolicStatePruning(mgrv);
    var small = mgrv.getBitvectorFormulaManager().makeBitvector(8, 1);
    var a = pruning.writeValue(new SymbolicHistory.Builder(), "T/4/1", small);
    var b = pruning.writeValue(new SymbolicHistory.Builder(), "T/4/1", number(1));
    assertThat(mgrv.extractVariableNames(a)).containsNoneIn(mgrv.extractVariableNames(b));
  }
}

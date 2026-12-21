// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.junit.After;
import org.junit.Before;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.core.defaults.FlatLatticeDomain;
import org.sosy_lab.cpachecker.core.defaults.SingletonPrecision;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Access;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Read;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Kind;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Publication;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadTransfer.Effect;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BitvectorFormula;

public class SymbolicThreadMergeTest extends SolverViewBasedTest0 {
  private static final String MUTEX = "mutex:m";
  private final CFANode node = CFANode.newDummyCFANode("worker");
  private SymbolicHistorySolver checker;

  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  @Before
  public void setup() {
    checker = new SymbolicHistorySolver(solver);
  }

  @After
  public void closeChecker() {
    checker.close();
  }

  private BitvectorFormula num(int n) {
    return mgrv.getBitvectorFormulaManager().makeBitvector(32, n);
  }

  private BitvectorFormula var(String n) {
    return mgrv.getBitvectorFormulaManager().makeVariable(32, n);
  }

  private SymbolicThreadState branch(int i) {
    var h = new SymbolicHistory.Builder();
    for (var id : List.of("u0", "u1")) {
      h.event(id, id, "release", null);
      h.writes.put(id, new Access(id, MUTEX, num(0)));
    }
    h.event("reader/1/0", "reader", "acquire", null);
    h.reads.put("reader/1/0", new Read(new Access("reader/1/0", MUTEX, var("free")), "u" + i));
    h.writes.put("reader/1/0", new Access("reader/1/0", MUTEX, num(1)));
    h.data.add(mgrv.makeEqual(var("branch"), num(i)));
    return new SymbolicThreadState(
        "reader",
        node,
        2,
        Map.of(),
        List.of(),
        Map.of(),
        Set.of(MUTEX),
        List.of(),
        Set.of(),
        "reader/1/0",
        h.build(),
        null,
        false,
        false);
  }

  private SymbolicThreadModularState projection(SymbolicThreadState state, String id) {
    var p = new Publication(MUTEX, new Effect(id, state.history()));
    return new SymbolicThreadModularState(
        Kind.PROJECTION, state, null, List.of(p), List.of(), null);
  }

  private SymbolicThreadMerge operator(boolean lock, boolean pub) {
    return new SymbolicThreadMerge(new FlatLatticeDomain(), mgrv, lock, pub);
  }

  private SymbolicThreadModularState merge(
      SymbolicThreadMerge op, SymbolicThreadModularState a, SymbolicThreadModularState b) {
    return (SymbolicThreadModularState) op.merge(a, b, SingletonPrecision.getInstance());
  }

  @Test
  public void lockJoinCoversBothAndIsIdempotent() throws Exception {
    var a = SymbolicThreadModularState.run(branch(0));
    var b = SymbolicThreadModularState.run(branch(1));
    var op = operator(true, false);
    var joined = merge(op, a, b);
    assertThat(joined.disjuncts()).hasSize(2);
    assertThat(op.isLessOrEqual(a, joined)).isTrue();
    assertThat(op.isLessOrEqual(b, joined)).isTrue();
    assertThat(merge(op, a, joined)).isSameInstanceAs(joined);
    assertThat(merge(operator(false, true), a, b)).isSameInstanceAs(b);
    var different = new SymbolicHistory.Builder(a.local().history());
    different.event("extra", "reader", "extra", "reader/1/0");
    assertThat(
            merge(op, SymbolicThreadModularState.run(a.local().withHistory(different.build())), b))
        .isSameInstanceAs(b);
  }

  @Test
  public void projectionJoinsOnlySameWriteAndExportsBothAlternatives() throws Exception {
    var a = projection(branch(0), "u0");
    var b = projection(branch(1), "u0");
    var op = operator(false, true);
    var joined = merge(op, a, b);
    assertThat(joined.publications()).hasSize(1);
    var h = joined.publications().get(0).effect().history();
    assertThat(h.reads().get("reader/1/0").sources()).containsExactly("u0", "u1");
    assertThat(op.isLessOrEqual(a, joined)).isTrue();
    assertThat(merge(op, projection(branch(0), "u1"), b)).isSameInstanceAs(b);
    assertThat(merge(operator(true, false), a, b)).isSameInstanceAs(b);
    var narrowed = new SymbolicHistory.Builder(h);
    assertThat(narrowed.includeRead(branch(1).history().reads().get("reader/1/0"))).isTrue();
    narrowed.data.add(mgrv.makeEqual(var("branch"), num(0)));
    assertThat(checker.feasible(narrowed.build())).isFalse();
  }

  @Test
  public void branchingReplayAndProjectionKeepSourceCorrelation() throws Exception {
    org.junit.Assume.assumeTrue(SymbolicStatePruning.PREDICATE);
    var a = SymbolicThreadModularState.run(branch(0));
    var b = SymbolicThreadModularState.run(branch(1));
    var joined = merge(operator(true, false), b, a);
    var domain =
        new SymbolicPredicateDomain(
            solver,
            config,
            logger,
            ShutdownNotifier.createDummy(),
            MachineModel.LINUX32,
            Optional.empty(),
            List.of());
    var projected = domain.project(joined.local()).history();
    var next = new SymbolicHistory.Builder(projected);
    next.data.add(mgrv.makeEqual(var("branch"), num(1)));
    var valid = SymbolicPathTrace.validate(next.build().trace(), checker);
    assertThat(valid.validated()).isTrue();
    assertThat(valid.recovery().history().reads().get("reader/1/0").source()).isEqualTo("u1");
    assertThat(next.includeRead(a.local().history().reads().get("reader/1/0"))).isTrue();
    assertThat(checker.feasible(next.build())).isFalse();
    assertThat(SymbolicPathTrace.validate(next.build().trace(), checker).validated()).isFalse();
  }

  @Test
  public void differentAddressesCannotSelectAnExcludedStoreWithAnEqualClock() throws Exception {
    var h = new SymbolicHistory.Builder();
    h.event("w0", "A", "write", null);
    h.event("w1", "B", "write", null);
    h.event("load", "C", "read", null);
    h.writes.put("w0", new Access("w0", "int", num(1), num(100)));
    h.writes.put("w1", new Access("w1", "int", num(2), num(200)));
    var load = new Access("load", "int", var("v"), var("ptr"));
    h.reads.put("load", new Read(load, "w0"));
    h.data.add(mgrv.makeEqual(var("branch"), num(0)));
    var a = h.build();
    h.reads.put("load", new Read(load, "w1"));
    h.data.clear();
    h.data.add(mgrv.makeEqual(var("branch"), num(1)));
    var c = new SymbolicHistory.Builder(SymbolicHistory.combine(List.of(a, h.build()), mgrv));
    c.data.add(imgrv.equal(imgrv.makeVariable("stm.clock.w0"), imgrv.makeVariable("stm.clock.w1")));
    assertThat(c.includeRead(new Read(load, "w1"))).isTrue();
    assertThat(checker.feasible(c.build())).isTrue();
    c.data.add(mgrv.makeEqual(var("branch"), num(0)));
    assertThat(checker.feasible(c.build())).isFalse();
  }
}

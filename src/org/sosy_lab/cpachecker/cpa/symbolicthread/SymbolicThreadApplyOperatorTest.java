// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.util.List;
import java.util.Map;
import java.util.Set;
import org.junit.Before;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.sosy_lab.cpachecker.cfa.ast.FileLocation;
import org.sosy_lab.cpachecker.cfa.model.BlankEdge;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Access;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Kind;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Pending;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Publication;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadTransfer.Effect;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;

@RunWith(Parameterized.class)
public class SymbolicThreadApplyOperatorTest extends SolverViewBasedTest0 {
  private final Solvers backend;
  private SymbolicThreadApplyOperator operator;
  private SymbolicThreadState source;
  private BlankEdge edge;

  @Parameterized.Parameters(name = "{0}")
  public static Object[] backends() {
    return new Object[] {Solvers.MATHSAT5, Solvers.SMTINTERPOL};
  }

  public SymbolicThreadApplyOperatorTest(Solvers pBackend) {
    backend = pBackend;
  }

  @Override
  protected Solvers solverToUse() {
    return backend;
  }

  @Before
  public void setup() {
    operator = new SymbolicThreadApplyOperator(mgrv);
    var node = CFANode.newDummyCFANode("reader");
    edge = new BlankEdge("", FileLocation.DUMMY, node, CFANode.newDummyCFANode("reader"), "read");
    source =
        new SymbolicThreadState(
            "reader",
            node,
            0,
            Map.of(),
            List.of(),
            Map.of(),
            Set.of(),
            List.of(),
            Set.of(),
            "",
            SymbolicHistory.empty(),
            null,
            false,
            false);
  }

  private SymbolicThreadExecution execution(SymbolicHistory prefix) {
    return new SymbolicThreadExecution(
        source, edge, 0, source.withHistory(prefix), List.of(), Set.of(), Set.of(), null, 0, 0);
  }

  private Pending pending(String event, SymbolicHistory prefix) {
    return new Pending(
        execution(prefix), "x", new Access(event, "x", imgrv.makeVariable("read." + event)));
  }

  private SymbolicHistory write(String event, String location, int value) {
    var h = new SymbolicHistory.Builder();
    h.event(event, "writer", event, null);
    h.writes.put(event, new Access(event, location, imgrv.makeNumber(value)));
    return h.build();
  }

  private SymbolicThreadModularState projection(String key, Effect effect) {
    return new SymbolicThreadModularState(
        Kind.PROJECTION, source, null, List.of(new Publication(key, effect)), List.of(), null);
  }

  @Test
  public void matchesLocationRatherThanSsaSymbolAndImportsWholeHistory() {
    var pending = pending("r", SymbolicHistory.empty());
    var history = new SymbolicHistory.Builder(write("w", "x", 7));
    history.event("dependency", "other", "dependency", null);
    history.data.add(imgrv.equal(imgrv.makeVariable("writer.local"), imgrv.makeNumber(3)));
    var result =
        (SymbolicThreadModularState)
            operator.apply(
                SymbolicThreadModularState.pending(pending),
                projection("x", new Effect("w", history.build())));
    assertThat(result).isNotNull();
    assertThat(result.kind()).isEqualTo(Kind.APPLIED);
    var imported = result.resolved().get(0).history();
    assertThat(imported.events()).containsKey("dependency");
    assertThat(imported.data()).containsAtLeastElementsIn(history.data);
    assertThat(imported.reads().get("r").source()).isEqualTo("w");
  }

  @Test
  public void pendingReadsResolveExistingSourcesWithoutPublishingThem() {
    var history = new SymbolicHistory.Builder(write("w", "x", 1));
    history.include(write("other", "y", 2));
    var pending = pending("r", history.build());
    var receiver = SymbolicThreadModularState.pending(pending);
    assertThat(operator.project(receiver, SymbolicThreadModularState.run(source))).isNull();
    var sources = SymbolicThreadTransfer.localSources(pending);
    assertThat(sources).containsExactly(new Effect("w", pending.prefix()));
    assertThat(SymbolicThreadApplyOperator.compatible(pending, sources.get(0), mgrv)).isNotNull();
  }

  @Test
  public void synchronizationObligationsDoNotReadLocalWrites() {
    var pending = new Pending(execution(write("w", "x", 1)), "x", null);
    assertThat(SymbolicThreadTransfer.localSources(pending)).isEmpty();
  }

  @Test
  public void unmatchedLocationsAndNonPendingStatesCannotConsumeEffects() {
    var effect = projection("y", new Effect("w", write("w", "y", 1)));
    assertThat(
            operator.apply(
                SymbolicThreadModularState.pending(pending("r", SymbolicHistory.empty())), effect))
        .isNull();
    assertThat(operator.apply(SymbolicThreadModularState.run(source), effect)).isNull();
  }

  @Test
  public void repeatedApplicationReturnsEquivalentSuccessor() {
    var receiver = SymbolicThreadModularState.pending(pending("r", SymbolicHistory.empty()));
    var effect = projection("x", new Effect("w", write("w", "x", 1)));
    var first = operator.apply(receiver, effect);
    assertThat(first).isNotNull();
    assertThat(operator.apply(receiver, effect)).isEqualTo(first);
    // A discarded application must not consume this component's receiver/effect pair.
    var equivalentReceiver =
        SymbolicThreadModularState.pending(pending("r", SymbolicHistory.empty()));
    assertThat(operator.apply(equivalentReceiver, effect)).isEqualTo(first);
  }

  @Test
  public void overlappingProjectionBundlesDoNotConsumeSources() {
    var receiver = SymbolicThreadModularState.pending(pending("r", SymbolicHistory.empty()));
    var a = new Effect("a", write("a", "x", 1));
    var b = new Effect("b", write("b", "x", 2));
    var singleton = projection("x", a);
    var bundle =
        new SymbolicThreadModularState(
            Kind.PROJECTION,
            source,
            null,
            List.of(new Publication("x", a), new Publication("x", b)),
            List.of(),
            null);
    var first = operator.apply(receiver, singleton);
    assertThat(first).isNotNull();
    var both = (SymbolicThreadModularState) operator.apply(receiver, bundle);
    assertThat(both).isNotNull();
    assertThat(both.resolved().stream().map(r -> r.effect()).toList()).containsExactly(a, b);
    assertThat(both).isEqualTo(new SymbolicThreadApplyOperator(mgrv).apply(receiver, bundle));
    assertThat(operator.apply(receiver, bundle)).isEqualTo(both);
    assertThat(operator.apply(receiver, singleton)).isEqualTo(first);
  }

  @Test
  public void sameReadOccurrenceCannotChangeItsSelectedSource() {
    var h = new SymbolicHistory.Builder();
    var access = new Access("r", "x", imgrv.makeVariable("read.r"));
    h.reads.put("r", new SymbolicHistory.Read(access, "old"));
    var receiver = SymbolicThreadModularState.pending(pending("r", h.build()));
    assertThat(operator.apply(receiver, projection("x", new Effect("w", write("w", "x", 1)))))
        .isNull();
  }

  @Test
  public void existingWriteUsesLocalSourceWithoutDuplicatingPublicApplication() {
    var history = write("w", "x", 1);
    var pending = pending("r", history);
    var receiver = SymbolicThreadModularState.pending(pending);
    var effect = new Effect("w", history);
    assertThat(operator.apply(receiver, projection("x", effect))).isNull();
    var localEffect = SymbolicThreadTransfer.localSources(pending).get(0);
    assertThat(SymbolicThreadApplyOperator.compatible(pending, effect, mgrv))
        .isEqualTo(SymbolicThreadApplyOperator.compatible(pending, localEffect, mgrv));
  }

  @Test
  public void existingWriteWithAdditionalHistoryStillApplies() {
    var prefix = write("w", "x", 1);
    var pending = pending("r", prefix);
    var history = new SymbolicHistory.Builder(prefix);
    history.event("later", "writer", "later", "w");
    var receiver = SymbolicThreadModularState.pending(pending);
    assertThat(operator.apply(receiver, projection("x", new Effect("w", history.build()))))
        .isNotNull();
  }
}

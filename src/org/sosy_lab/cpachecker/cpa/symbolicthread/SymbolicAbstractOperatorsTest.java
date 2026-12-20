// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.Base64;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.cpachecker.cfa.ast.FileLocation;
import org.sosy_lab.cpachecker.cfa.model.BlankEdge;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.cfa.types.c.CNumericTypes;
import org.sosy_lab.cpachecker.core.defaults.IdentityTransferRelation;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;

public class SymbolicAbstractOperatorsTest extends SolverViewBasedTest0 {
  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  @Test
  public void batchLimitRequiresProgressAndBlocksUseLocalSteps() throws Exception {
    var policy =
        new SymbolicCoarsePrecision(
            Configuration.builder()
                .setOption("cpa.symbolicThread.coarsePrecision", "BATCH")
                .setOption("cpa.symbolicThread.batchSize", "2")
                .setOption("cpa.symbolicThread.coarseBlockSize", "8")
                .build());
    assertThat(policy.full(1, 10)).isFalse();
    assertThat(policy.full(2, 0)).isFalse();
    assertThat(policy.full(2, 1)).isTrue();
    assertThat(policy.full(3, 1)).isTrue();
    assertThat(policy.retainData(0)).isFalse();
    assertThat(policy.retainData(7)).isTrue();
    assertThat(policy.retainData(8)).isFalse();
    assertThat(policy.retainData(9)).isTrue();
  }

  @Test
  public void persistentBlocksKeepValuesButStillLeaveTheFrontierAfterRefinement() throws Exception {
    var initial =
        Configuration.builder()
            .setOption("cpa.symbolicThread.coarsePrecision", "BATCH")
            .setOption("cpa.symbolicThread.coarseBlockSize", "8")
            .build();
    var standard = new SymbolicCoarsePrecision(initial);
    var persistent =
        new SymbolicCoarsePrecision(
            Configuration.builder()
                .copyFrom(initial)
                .setOption("cpa.symbolicThread.persistentBlocks", "true")
                .build());
    var precision = new SymbolicPathPrecision(true);
    var binding = precision.bind();
    try (binding) {
      assertThat(standard.retainData(7)).isTrue();
      assertThat(persistent.retainData(7)).isTrue();
      SymbolicPathPrecision.requestRefinement(Set.of(42));
      assertThat(persistent.frontier()).isTrue();
      precision.install();
      assertThat(persistent.frontier()).isFalse();
      assertThat(standard.retainData(7)).isFalse();
      assertThat(persistent.retainData(7)).isTrue();
      assertThat(persistent.retainData(8)).isFalse();
      assertThat(persistent.retainData(9)).isTrue();
      assertThat(persistent.retainData(16)).isFalse();
    }
  }

  private BitvectorFormula variable(String name) {
    return mgrv.getBitvectorFormulaManager().makeVariable(32, name);
  }

  private BooleanFormula zero(BitvectorFormula x) {
    return mgrv.makeEqual(x, mgrv.getBitvectorFormulaManager().makeBitvector(32, 0));
  }

  private SymbolicThreadState state(CFANode node, int step, SymbolicHistory history) {
    return new SymbolicThreadState(
        "main",
        node,
        step,
        Map.of("main::x", new SymbolicThreadState.Value(variable("x." + step), CNumericTypes.INT)),
        List.of(),
        Map.of(),
        Set.of(),
        List.of(),
        Set.of(),
        "",
        history,
        null,
        false,
        false);
  }

  private SymbolicPredicateDomain domain(boolean enabled) throws Exception {
    var conf =
        Configuration.builder()
            .copyFrom(config)
            .setOption("cpa.symbolicThread.predicates.localCoverage", Boolean.toString(enabled))
            .build();
    return new SymbolicPredicateDomain(
        solver,
        conf,
        logger,
        ShutdownNotifier.createDummy(),
        MachineModel.LINUX32,
        Optional.empty(),
        List.of());
  }

  @Test
  public void coverageRenamesCurrentSlotsAndClosesDifferentIterations() throws Exception {
    var node = CFANode.newDummyCFANode("main");
    var a = state(node, 2, SymbolicHistory.empty().withData(Set.of(zero(variable("x.2")))));
    var b = state(node, 19, SymbolicHistory.empty().withData(Set.of(zero(variable("x.19")))));
    assertThat(a.getPartitionKey()).isEqualTo(b.getPartitionKey());
    assertThat(domain(false).isLessOrEqual(a, b)).isFalse();
    assertThat(domain(true).isLessOrEqual(a, b)).isTrue();
    assertThat(domain(true).isLessOrEqual(b, a)).isTrue();
  }

  @Test
  public void coverageRetainsImplicationDirectionAndRejectsOppositeValue() throws Exception {
    var node = CFANode.newDummyCFANode("main");
    var narrow = state(node, 2, SymbolicHistory.empty().withData(Set.of(zero(variable("x.2")))));
    var broad = state(node, 7, SymbolicHistory.empty());
    var opposite =
        state(node, 7, SymbolicHistory.empty().withData(Set.of(bmgrv.not(zero(variable("x.7"))))));
    var d = domain(true);
    assertThat(d.isLessOrEqual(narrow, broad)).isTrue();
    assertThat(d.isLessOrEqual(broad, narrow)).isFalse();
    assertThat(d.isLessOrEqual(narrow, opposite)).isFalse();
  }

  @Test
  public void coverageRejectsHistoricalValuesAndSharedSources() {
    var adapter = new SymbolicLocalCoverage(mgrv);
    var node = CFANode.newDummyCFANode("main");
    assertThat(
            adapter.summary(
                state(node, 2, SymbolicHistory.empty().withData(Set.of(zero(variable("old")))))))
        .isEmpty();
    var h = new SymbolicHistory.Builder();
    h.event("main/1/1", "main", "write", null);
    h.writes.put("main/1/1", new SymbolicHistory.Access("main/1/1", "shared", variable("w")));
    assertThat(adapter.summary(state(node, 2, h.build()))).isEmpty();
    var foreign = new SymbolicHistory.Builder();
    foreign.event("other/1/1", "other", "fork", null);
    assertThat(adapter.summary(state(node, 2, foreign.build()))).isEmpty();
  }

  private SymbolicThreadModularState pending(String key) {
    var node = CFANode.newDummyCFANode("main");
    var edge = new BlankEdge("", FileLocation.DUMMY, node, CFANode.newDummyCFANode("main"), "read");
    var h = new SymbolicHistory.Builder();
    h.steps.put("main/3", 42);
    h.event("main/3/1", "main", "read", null);
    var current = state(node, 3, h.build());
    var read = new SymbolicThreadState.Value(variable("read"), CNumericTypes.INT);
    var e =
        new SymbolicThreadExecution(
            current, edge, 2, current, List.of(read), Set.of(), Set.of(), null, 2, 0);
    return SymbolicThreadModularState.pending(
        new SymbolicThreadModularState.Pending(
            e,
            key,
            key.startsWith("exit:")
                ? null
                : new SymbolicHistory.Access("main/3/1", key, read.formula())));
  }

  @Test
  public void topReadAdvancesOneInstructionWithoutBindingASource() {
    var adapter = new SymbolicMemoryAbstraction(IdentityTransferRelation.INSTANCE, id -> false);
    var before = pending("shared");
    var after = (SymbolicThreadModularState) adapter.abstractSuccessor(before);
    assertThat(after.kind()).isEqualTo(SymbolicThreadModularState.Kind.INSTRUCTION);
    assertThat(after.execution().pc()).isEqualTo(3);
    assertThat(after.execution().values()).isEqualTo(before.pending().execution().values());
    assertThat(after.local().history().reads()).isEmpty();
    assertThat(after.local().history().writes()).isEqualTo(before.local().history().writes());
    var recovered = SymbolicPathTrace.recover(after.local().history().trace());
    assertThat(recovered.history()).isNull();
    assertThat(recovered.deferredSites()).containsExactly(42);
  }

  private SymbolicWriteCatalogue catalogue(String mode) throws Exception {
    return new SymbolicWriteCatalogue(
        mgrv, Configuration.builder().setOption("cpa.symbolicThread.writeCatalogue", mode).build());
  }

  @Test
  public void catalogueDefersEvenTrackedReadUntilNextPass() throws Exception {
    var policy = catalogue("CELL");
    var adapter =
        new SymbolicMemoryAbstraction(IdentityTransferRelation.INSTANCE, id -> true, true, policy);
    var read = pending("shared");
    var next = (SymbolicThreadModularState) adapter.abstractSuccessor(read);
    assertThat(next.kind()).isEqualTo(SymbolicThreadModularState.Kind.INSTRUCTION);
    var producer = new SymbolicHistory.Builder();
    assertThat(producer.include(next.local().history())).isTrue();
    var recovery = SymbolicPathTrace.recover(producer.build().trace());
    assertThat(recovery.history()).isNull();
    assertThat(policy.request(recovery.demands())).isEqualTo(1);
    assertThat(policy.retain("shared", null)).isFalse();
    policy.install();
    assertThat(policy.retain("shared", null)).isTrue();
    assertThat(adapter.abstractSuccessor(read)).isSameInstanceAs(read);
    assertThat(policy.retain("other", null)).isFalse();
    assertThat(policy.request(recovery.demands())).isEqualTo(0);
    var exit = pending("exit:worker");
    assertThat(adapter.abstractSuccessor(exit)).isSameInstanceAs(exit);
  }

  @Test
  public void cellsExcludeDisjointAddressesAndKeepSymbolicAliases() throws Exception {
    var bv = mgrv.getBitvectorFormulaManager();
    var x = bv.makeBitvector(32, 16);
    var y = bv.makeBitvector(32, 32);
    var ptr = variable("ptr");
    var readX = new SymbolicHistory.Access("r", "int", variable("v"), x);
    var indirect = new SymbolicHistory.Access("r", "int", variable("v"), ptr);
    for (String mode : List.of("REGION", "CELL")) {
      var policy = catalogue(mode);
      policy.request(Set.of(policy.missing(readX)));
      policy.install();
      assertThat(policy.missing(readX)).isNull();
      assertThat(policy.retain("int", x)).isTrue();
      assertThat(policy.retain("int", ptr)).isTrue();
      assertThat(policy.retain("other", ptr)).isFalse();
      assertThat(policy.retain("int", y)).isEqualTo(mode.equals("REGION"));
      if (mode.equals("CELL")) {
        policy.request(Set.of(policy.missing(indirect)));
        assertThat(policy.retain("int", y)).isFalse();
        policy.install();
      }
      assertThat(policy.missing(indirect)).isNull();
      assertThat(policy.retain("int", y)).isTrue();
    }
  }

  @Test
  public void omittedWriteRetainsItsPayloadAndOrderForExactReplay() {
    var builder = new SymbolicHistory.Builder();
    builder.event("A/1/1", "A", "first", null);
    builder.event("A/2/1", "A", "store", "A/1/1");
    var store = new SymbolicHistory.Builder();
    var access = new SymbolicHistory.Access("A/2/1", "int", variable("payload"), variable("p"));
    store.writes.put(access.event(), access);
    store.data.add(zero(variable("payload")));
    builder.replayOnly(store);
    var state = builder.build();
    assertThat(state.writes()).isEmpty();
    assertThat(state.data()).isEmpty();
    var exact = SymbolicPathTrace.recover(state.trace()).history();
    assertThat(exact.writes()).containsExactly(access.event(), access);
    assertThat(exact.data()).containsExactly(zero(variable("payload")));
    assertThat(exact.order()).containsExactly(new SymbolicHistory.Order("A/1/1", "A/2/1"));
  }

  @Test
  public void trackedReadsAndSynchronizationRetainTheirEffectProtocol() {
    var tracked = new SymbolicMemoryAbstraction(IdentityTransferRelation.INSTANCE, id -> true);
    var ordinary = pending("shared");
    assertThat(tracked.abstractSuccessor(ordinary)).isSameInstanceAs(ordinary);
    var coarse = new SymbolicMemoryAbstraction(IdentityTransferRelation.INSTANCE, id -> false);
    for (String key : List.of("mutex:m", "exit:worker")) {
      var before = pending(key);
      assertThat(coarse.abstractSuccessor(before)).isSameInstanceAs(before);
    }
  }

  @Test
  public void coarseLockAcquisitionDefersOnlyUntrackedSources() {
    var adapter =
        new SymbolicMemoryAbstraction(IdentityTransferRelation.INSTANCE, id -> false, true);
    var lock = pending("mutex:m");
    var after = (SymbolicThreadModularState) adapter.abstractSuccessor(lock);
    assertThat(after.kind()).isEqualTo(SymbolicThreadModularState.Kind.INSTRUCTION);
    assertThat(after.execution().pc()).isEqualTo(3);
    var recovered = SymbolicPathTrace.recover(after.local().history().trace());
    assertThat(recovered.history()).isNull();
    assertThat(recovered.deferredSites()).containsExactly(42);
    var precise =
        new SymbolicMemoryAbstraction(IdentityTransferRelation.INSTANCE, id -> true, true);
    assertThat(precise.abstractSuccessor(lock)).isSameInstanceAs(lock);
    var exit = pending("exit:worker");
    assertThat(adapter.abstractSuccessor(exit)).isSameInstanceAs(exit);
  }

  @Test
  public void frontierCollapsesDifferentMutexHistoriesButPreservesLifetimesAndProvenance()
      throws Exception {
    var conf =
        Configuration.builder()
            .copyFrom(config)
            .setOption("cpa.symbolicThread.coarsePrecision", "BATCH")
            .setOption("cpa.symbolicThread.abstractUnobservedSources", "true")
            .build();
    var policy = new SymbolicCoarsePrecision(conf);
    var sources = new SymbolicSourceAbstraction(conf, policy);
    var frontier =
        new SymbolicHistoryAbstraction(SymbolicHistoryAbstraction.Mode.FRONTIER, id -> false);
    var before = new SymbolicHistory.Builder();
    before.event(
        "main/0/1",
        "main",
        "malloc",
        null,
        false,
        new SymbolicHistory.Allocation("obj", variable("success")),
        false);
    before.event("main/1/1", "main", "spawn", "main/0/1", false, null, true);
    before.event("main/2/1", "main", "release", "main/1/1");
    var a = state(CFANode.newDummyCFANode("main"), 3, before.build());
    before.writes.put("main/2/1", new SymbolicHistory.Access("main/2/1", "mutex:m", variable("m")));
    var b = a.withHistory(before.build());
    var first = frontier.project(a.withHistory(sources.project(a)));
    var second = frontier.project(b.withHistory(sources.project(b)));
    assertThat(first).isEqualTo(second);
    assertThat(second.writes()).isEmpty();
    assertThat(second.events().keySet()).containsExactly("main/0/1", "main/1/1");
    assertThat(SymbolicPathTrace.recover(second.trace()).history().writes())
        .isEqualTo(b.history().writes());
  }

  @Test
  public void deferredSourceObligationSurvivesProducerImport() {
    var adapter = new SymbolicMemoryAbstraction(IdentityTransferRelation.INSTANCE, id -> false);
    var producer = (SymbolicThreadModularState) adapter.abstractSuccessor(pending("x"));
    var consumer = new SymbolicHistory.Builder();
    assertThat(consumer.include(producer.local().history())).isTrue();
    consumer.event("reader/5/1", "reader", "read producer", null);
    var recovered = SymbolicPathTrace.recover(consumer.build().trace());
    assertThat(recovered.history()).isNull();
    assertThat(recovered.deferredSites()).containsExactly(42);
  }

  @Test
  public void witnessRecoveryDoesNotEagerlyComputeRefinementVocabulary() {
    var counts = new int[2];
    var history =
        SymbolicPathTrace.annotate(
            SymbolicHistory.empty(),
            () -> {
              assertThat(SymbolicPathTrace.recovering()).isTrue();
              counts[0]++;
              return Set.of("ordinary");
            },
            () -> {
              assertThat(SymbolicPathTrace.recovering()).isTrue();
              counts[1]++;
              return Set.of("current");
            });
    var recovered = SymbolicPathTrace.recover(history.trace());
    assertThat(recovered.history()).isNotNull();
    assertThat(counts[0]).isEqualTo(0);
    assertThat(counts[1]).isEqualTo(0);
    assertThat(recovered.candidates()).containsExactly("ordinary");
    assertThat(counts[1]).isEqualTo(0);
    assertThat(recovered.currentCandidates()).containsExactly("current");
    recovered.currentCandidates();
    assertThat(counts[1]).isEqualTo(1);
    assertThat(SymbolicPathTrace.recovering()).isFalse();
  }

  @Test
  public void sourceTopOmitsOnlyUnobservedPublishedWritesAndPreservesReplay() {
    var h = new SymbolicHistory.Builder();
    h.event("main/1/1", "main", "ordinary write", null);
    h.event("main/1/2", "main", "mutex write", "main/1/1");
    h.writes.put("main/1/1", new SymbolicHistory.Access("main/1/1", "x", variable("w")));
    h.writes.put("main/1/2", new SymbolicHistory.Access("main/1/2", "mutex:m", variable("m")));
    var before = state(CFANode.newDummyCFANode("main"), 2, h.build());
    var policy = new SymbolicSourceAbstraction(true, () -> 0);
    var after = before.withHistory(policy.project(before));
    assertThat(after.history().writes().keySet()).containsExactly("main/1/2");
    assertThat(SymbolicPathTrace.recover(after.history().trace()).history().writes())
        .isEqualTo(before.history().writes());
    var publication =
        new SymbolicThreadModularState.Publication(
            "x", new SymbolicThreadTransfer.Effect("main/1/1", before.history()));
    assertThat(policy.retainPublication(publication, before, after)).isFalse();
    assertThat(new SymbolicSourceAbstraction(true, () -> 1).project(before))
        .isSameInstanceAs(before.history());
  }

  @Test
  public void sourceTopPreservesUnpublishedAndConcreteReadSources() {
    var h = new SymbolicHistory.Builder();
    h.event("main/1/1", "main", "write", null);
    h.writes.put("main/1/1", new SymbolicHistory.Access("main/1/1", "x", variable("w")));
    var original = state(CFANode.newDummyCFANode("main"), 2, h.build());
    var pending =
        new SymbolicThreadState(
            original.actor(),
            original.node(),
            original.step(),
            original.locals(),
            original.stack(),
            original.handles(),
            original.heldLocks(),
            List.of(),
            Set.of("main/1/1"),
            original.last(),
            original.history(),
            null,
            false,
            false);
    var policy = new SymbolicSourceAbstraction(true, () -> 0);
    assertThat(policy.project(pending).writes()).isEqualTo(original.history().writes());
    h.event("main/2/1", "main", "read", "main/1/1");
    h.includeRead(
        new SymbolicHistory.Read(
            new SymbolicHistory.Access("main/2/1", "x", variable("r")), "main/1/1"));
    assertThat(policy.project(original.withHistory(h.build())).writes())
        .isEqualTo(original.history().writes());
  }

  private String encoded(BooleanFormula formula) {
    return Base64.getUrlEncoder()
        .withoutPadding()
        .encodeToString(mgrv.dumpFormula(formula).toString().getBytes(StandardCharsets.UTF_8));
  }

  @Test
  public void errorPathProjectionLearnsIntermediateLoopValue() throws Exception {
    var conf =
        Configuration.builder()
            .copyFrom(config)
            .setOption("cpa.symbolicThread.predicates.currentFirstRefinement", "true")
            .build();
    var d =
        new SymbolicPredicateDomain(
            solver,
            conf,
            logger,
            ShutdownNotifier.createDummy(),
            MachineModel.LINUX32,
            Optional.empty(),
            List.of());
    var node = CFANode.newDummyCFANode("main");
    var history = new SymbolicHistory.Builder();
    history.data.add(zero(variable("x.1")));
    var initial = state(node, 1, history.build());
    var first = d.project(initial);
    var bv = mgrv.getBitvectorFormulaManager();
    var incremented =
        new SymbolicThreadState(
            "main",
            node,
            2,
            Map.of(
                "main::x",
                new SymbolicThreadState.Value(
                    bv.add(first.locals().get("main::x").formula(), bv.makeBitvector(32, 1)),
                    CNumericTypes.INT)),
            List.of(),
            Map.of(),
            Set.of(),
            List.of(),
            Set.of(),
            "",
            first.history(),
            null,
            false,
            false);
    var second = d.project(incremented);
    assertThat(second.history().data()).isEmpty();
    var recovered = SymbolicPathTrace.recover(second.history().trace());
    var expected =
        mgrv.makeEqual(d.template("L:main::x:32", variable("x")), bv.makeBitvector(32, 1));
    boolean found = false;
    for (String candidate : recovered.currentCandidates()) {
      var formula =
          mgrv.parse(new String(Base64.getUrlDecoder().decode(candidate), StandardCharsets.UTF_8));
      found |= solver.isUnsat(bmgrv.xor(formula, expected));
    }
    assertThat(found).isTrue();
    assertThat(SymbolicPathTrace.recovering()).isFalse();
  }

  @Test
  public void currentFirstRefinementDefersHistoricalAtomsThenFallsBack() throws Exception {
    var d = domain(false);
    var local = zero(d.template("L:main::x:32", variable("x")));
    var write = zero(d.template("W:writer/1/1:shared:32", variable("w")));
    var candidates = Set.of(encoded(local), encoded(write));
    var file = Files.createTempFile("current-first-", ".precision");
    String old = System.getProperty("symbolic.precision");
    try {
      System.clearProperty("symbolic.precision");
      var first = new SymbolicPredicatePrecision(config, mgrv, List.of());
      assertThat(first.refineCurrentFirst(candidates, file)).isEqualTo(1);
      System.setProperty("symbolic.precision", file.toString());
      var second = new SymbolicPredicatePrecision(config, mgrv, List.of());
      assertThat(second.snapshot().global().predicates()).containsExactly(local);
      assertThat(second.refineCurrentFirst(candidates, file)).isEqualTo(1);
      var third = new SymbolicPredicatePrecision(config, mgrv, List.of());
      assertThat(third.snapshot().global().predicates()).containsExactly(local, write);
      var anotherLocal = zero(d.template("L:main::y:32", variable("y")));
      var anotherWrite = zero(d.template("W:writer/2/1:shared:32", variable("w2")));
      // Two persisted preference rounds have elapsed: a new local fact must no longer postpone
      // a newly available historical fact in the same rejected error.
      assertThat(
              third.refineCurrentFirst(Set.of(encoded(anotherLocal), encoded(anotherWrite)), file))
          .isEqualTo(2);
    } finally {
      if (old == null) {
        System.clearProperty("symbolic.precision");
      } else {
        System.setProperty("symbolic.precision", old);
      }
      Files.deleteIfExists(file);
    }
  }
}

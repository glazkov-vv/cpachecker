// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.util.Set;
import org.junit.After;
import org.junit.Before;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Access;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Order;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Read;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;

@RunWith(Parameterized.class)
public class SymbolicHistorySolverTest extends SolverViewBasedTest0 {
  private SymbolicHistorySolver checker;
  private final Solvers backend;
  private final boolean usePrefixSolver;

  @Parameters(name = "{0}, prefix={1}")
  public static Object[] backends() {
    return new Object[][] {
      {Solvers.MATHSAT5, false},
      {Solvers.MATHSAT5, true},
      {Solvers.SMTINTERPOL, false},
      {Solvers.SMTINTERPOL, true}
    };
  }

  public SymbolicHistorySolverTest(Solvers pBackend, boolean pUsePrefixSolver) {
    usePrefixSolver = pUsePrefixSolver;
    backend = pBackend;
  }

  @Override
  protected Solvers solverToUse() {
    return backend;
  }

  @Before
  public void setup() {
    checker =
        new SymbolicHistorySolver(
            solver, true, true, backend != Solvers.SMTINTERPOL, 50000, usePrefixSolver);
  }

  @After
  public void closeChecker() {
    checker.close();
  }

  private void write(
      SymbolicHistory.Builder h, String id, String actor, String location, int value) {
    h.event(id, actor, id, null);
    h.writes.put(id, new Access(id, location, imgrv.makeNumber(value)));
  }

  private void read(
      SymbolicHistory.Builder h,
      String id,
      String actor,
      String location,
      int value,
      String source) {
    h.event(id, actor, id, null);
    h.reads.put(id, new Read(new Access(id, location, imgrv.makeNumber(value)), source));
  }

  @Test
  public void ufReadRequiresBothAddressAndStoredValue() throws Exception {
    // The joint memory encoding uses native bitvectors.
    org.junit.Assume.assumeTrue(backend == Solvers.MATHSAT5);
    var bv = solver.getFormulaManager().getBitvectorFormulaManager();
    var ptr = bv.makeVariable(64, "ptr");
    var cell = bv.makeBitvector(64, 32);
    var value = bv.makeBitvector(32, 7);
    var h = new SymbolicHistory.Builder();
    h.event("w", "writer", "store", null);
    h.event("r", "reader", "load", null);
    h.writes.put("w", new Access("w", "int", value, ptr));
    h.reads.put("r", new Read(new Access("r", "int", value, cell), "w"));
    var prefix = h.build();
    assertThat(checker.feasible(prefix)).isTrue();
    assertThat(checker.validateRecoveredPath(prefix)).isTrue();
    h.data.add(bv.equal(ptr, bv.makeBitvector(64, 64)));
    assertThat(checker.feasible(h.build(), prefix)).isFalse();
    assertThat(checker.validateRecoveredPath(h.build())).isFalse();
    var mismatch = new SymbolicHistory.Builder(prefix);
    mismatch.reads.put("r", new Read(new Access("r", "int", bv.makeBitvector(32, 8), cell), "w"));
    assertThat(checker.feasible(mismatch.build())).isFalse();
    assertThat(checker.validateRecoveredPath(mismatch.build())).isFalse();
  }

  @Test
  public void lateSymbolicStoreOnlyBlocksAliasingRead() throws Exception {
    org.junit.Assume.assumeTrue(backend == Solvers.MATHSAT5);
    var bv = solver.getFormulaManager().getBitvectorFormulaManager();
    var ptr = bv.makeVariable(64, "ptr");
    var cell = bv.makeBitvector(64, 32);
    var value = bv.makeBitvector(32, 7);
    var h = new SymbolicHistory.Builder();
    h.event("w", "main", "store", null);
    h.event("r", "main", "load", "w");
    h.writes.put("w", new Access("w", "int", value, cell));
    h.reads.put("r", new Read(new Access("r", "int", value, cell), "w"));
    var prefix = h.build();
    assertThat(checker.feasible(prefix)).isTrue();
    // Even an equal-value write matters for the identity of the selected source.
    h.event("other", "writer", "store", "w");
    h.order.add(new Order("other", "r"));
    h.writes.put("other", new Access("other", "int", value, ptr));
    var imported = h.build();
    assertThat(checker.feasible(imported, prefix)).isTrue();
    assertThat(checker.validateRecoveredPath(imported)).isTrue();
    h.data.add(bv.equal(ptr, cell));
    assertThat(checker.feasible(h.build(), imported)).isFalse();
    assertThat(checker.validateRecoveredPath(h.build())).isFalse();
  }

  @Test
  public void aLateImportInvalidatesAnExistingRead() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "init", "main", "x", 0);
    read(h, "r", "reader", "x", 0, "init");
    assertThat(checker.feasible(h.build())).isTrue();
    var effect = new SymbolicHistory.Builder();
    write(effect, "w", "writer", "x", 1);
    assertThat(h.include(effect.build())).isTrue();
    h.order.add(new Order("init", "w"));
    h.order.add(new Order("w", "r"));
    assertThat(checker.feasible(h.build())).isFalse();
  }

  @Test
  public void repeatedObservationDoesNotCreateOrRelocateAWrite() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "w", "writer", "x", 1);
    read(h, "r1", "reader", "x", 1, "w");
    read(h, "r2", "reader", "x", 1, "w");
    h.order.add(new Order("r1", "r2"));
    assertThat(checker.feasible(h.build())).isTrue();
    assertThat(h.writes).hasSize(1);
  }

  @Test
  public void commonOrderRejectsStoreBufferingZeroZero() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "ix", "main", "x", 0);
    write(h, "iy", "main", "y", 0);
    write(h, "wx", "A", "x", 1);
    write(h, "wy", "B", "y", 1);
    read(h, "ry", "A", "y", 0, "iy");
    read(h, "rx", "B", "x", 0, "ix");
    h.order.add(new Order("ix", "wx"));
    h.order.add(new Order("iy", "wy"));
    h.order.add(new Order("wx", "ry"));
    h.order.add(new Order("wy", "rx"));
    assertThat(checker.feasible(h.build())).isFalse();
  }

  @Test
  public void effectsCannotCombineDifferentOwnerBranchesOrReadSources() {
    var first = new SymbolicHistory.Builder();
    var second = new SymbolicHistory.Builder();
    first.steps.put("A/3", 11);
    second.steps.put("A/3", 12);
    assertThat(first.include(second.build())).isFalse();
    first = new SymbolicHistory.Builder();
    second = new SymbolicHistory.Builder();
    read(first, "r", "A", "x", 1, "w1");
    read(second, "r", "A", "x", 1, "w2");
    assertThat(first.include(second.build())).isFalse();
  }

  @Test
  public void nextOccurrenceCanFollowAnInterveningForeignEvent() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "A0", "A", "x", 1);
    read(h, "B", "B", "x", 1, "A0");
    write(h, "A1", "A", "x", 2);
    h.order.add(new Order("B", "A1"));
    assertThat(checker.feasible(h.build())).isTrue();
    h.order.add(new Order("A1", "A0"));
    assertThat(checker.feasible(h.build())).isFalse();
  }

  @Test
  public void atomicCompletionPreventsAnIntermediateObservation() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "iy", "main", "y", 0);
    h.event("begin", "A", "begin", "iy");
    write(h, "wx", "A", "x", 1);
    write(h, "wy", "A", "y", 1);
    h.order.add(new Order("begin", "wx"));
    h.order.add(new Order("wx", "wy"));
    h.event("end", "A", "end", "wy");
    read(h, "rx", "B", "x", 1, "wx");
    read(h, "ry", "B", "y", 0, "iy");
    h.order.add(new Order("rx", "ry"));
    assertThat(checker.feasible(h.build())).isTrue();
    h.atomicEnds.put("begin", "end");
    assertThat(checker.feasible(h.build())).isFalse();
  }

  @Test
  public void independentQueriesDoNotRetainEachOthersAssumptions() throws Exception {
    var x = imgrv.makeVariable("choice");
    var a = new SymbolicHistory.Builder();
    var b = new SymbolicHistory.Builder();
    a.data.add(imgrv.equal(x, imgrv.makeNumber(0)));
    b.data.add(imgrv.equal(x, imgrv.makeNumber(1)));
    assertThat(checker.feasible(a.build())).isTrue();
    assertThat(checker.feasible(b.build())).isTrue();
    var conflict = new SymbolicHistory.Builder(a.build());
    conflict.include(b.build());
    assertThat(checker.feasible(conflict.build(), a.build())).isFalse();
    conflict.event("irrelevant", "other", "irrelevant", null);
    assertThat(checker.feasible(conflict.build())).isFalse();
    b.event("still-independent", "other", "independent", null);
    assertThat(checker.feasible(b.build())).isTrue();
  }

  @Test
  public void closingAnAtomicSectionDeactivatesItsOpenConstraint() throws Exception {
    var h = new SymbolicHistory.Builder();
    h.event("begin", "A", "begin", null);
    h.event("foreign", "B", "foreign", "begin");
    h.atomicEnds.put("begin", "");
    var open = h.build();
    assertThat(checker.feasible(open)).isFalse();
    h.event("end", "A", "end", "begin");
    h.order.add(new Order("end", "foreign"));
    h.atomicEnds.put("begin", "end");
    var closed = h.build();
    assertThat(checker.feasible(closed, open)).isTrue();
    // An independent ordering requirement identical to the removed open constraint survives.
    h.order.add(new Order("foreign", "begin"));
    assertThat(checker.feasible(h.build(), closed)).isFalse();
  }

  @Test
  public void replacedDataDoesNotConstrainTheNextQuery() throws Exception {
    var x = imgrv.makeVariable("forgotten");
    var before = new SymbolicHistory.Builder();
    before.data.add(imgrv.equal(x, imgrv.makeNumber(1)));
    var original = before.build();
    assertThat(checker.feasible(original)).isTrue();
    var after = original.withData(Set.of(imgrv.greaterThan(x, imgrv.makeNumber(0))));
    var extension = new SymbolicHistory.Builder(after);
    extension.data.add(imgrv.equal(x, imgrv.makeNumber(2)));
    assertThat(checker.feasible(extension.build(), original)).isTrue();
    assertThat(checker.feasible(after, extension.build())).isTrue();
  }

  @Test
  public void siblingsWithoutExplicitParentShareOnlyTheirCommonClauses() throws Exception {
    org.junit.Assume.assumeTrue(usePrefixSolver);
    var x = imgrv.makeVariable("sibling");
    var positive = imgrv.greaterThan(x, imgrv.makeNumber(0));
    var zero = imgrv.equal(x, imgrv.makeNumber(0));
    var one = imgrv.equal(x, imgrv.makeNumber(1));
    var two = imgrv.equal(x, imgrv.makeNumber(2));
    try (var prefix = new SymbolicPrefixProver(solver, false, 50000)) {
      assertThat(prefix.isUnsat(Set.of(positive, one))).isFalse();
      assertThat(prefix.isUnsat(Set.of(positive, two))).isFalse();
      assertThat(prefix.retainedClauses()).isEqualTo(0);
      assertThat(prefix.isUnsat(Set.of(positive, zero))).isTrue();
      assertThat(prefix.retainedClauses()).isEqualTo(1);
      assertThat(prefix.isUnsat(Set.of(positive))).isFalse();
      assertThat(prefix.isUnsat(Set.of())).isFalse();
      assertThat(prefix.isUnsat(Set.of(zero))).isFalse();
    }
  }

  @Test
  public void resettingTheProverKeepsQueriesIndependent() throws Exception {
    try (var resetting =
        new SymbolicHistorySolver(
            solver, true, true, backend != Solvers.SMTINTERPOL, 1, usePrefixSolver)) {
      var x = imgrv.makeVariable("reset-choice");
      var h = new SymbolicHistory.Builder();
      h.data.add(imgrv.equal(x, imgrv.makeNumber(0)));
      assertThat(resetting.feasible(h.build())).isTrue();
      h = new SymbolicHistory.Builder();
      h.data.add(imgrv.equal(x, imgrv.makeNumber(1)));
      assertThat(resetting.feasible(h.build())).isTrue();
      h.data.add(imgrv.equal(x, imgrv.makeNumber(0)));
      assertThat(resetting.feasible(h.build())).isFalse();
      h = new SymbolicHistory.Builder();
      h.data.add(imgrv.equal(x, imgrv.makeNumber(2)));
      assertThat(resetting.feasible(h.build())).isTrue();
    }
  }

  @Test
  public void constraintViewHandlesAtomicAndOrdinaryOverlapAcrossSnapshots() {
    var encoder = new SymbolicHistoryConstraints(mgrv);
    var h = new SymbolicHistory.Builder();
    h.event("begin", "A", "begin", null);
    h.event("foreign", "B", "foreign", null);
    h.atomicEnds.put("begin", "");
    var open = h.build();
    var first = encoder.view(open, SymbolicHistory.empty());
    var original = encoder.constraints(open, SymbolicHistory.empty());

    // The same constraint now has two justifications, but must occur exactly once.
    h.order.add(new Order("foreign", "begin"));
    var duplicate = h.build();
    var both = encoder.view(duplicate, open);
    assertThat(both).containsExactlyElementsIn(original).inOrder();
    assertThat(both).hasSize(original.size());

    // Closing the section replaces the atomic justification, leaving the ordinary one.
    h.event("end", "A", "end", "begin");
    h.atomicEnds.put("begin", "end");
    var closed = h.build();
    var last = encoder.view(closed, duplicate);
    assertThat(last).containsExactlyElementsIn(encoder.constraints(closed, duplicate)).inOrder();
    assertThat(last.containsAll(original)).isTrue();
    assertThat(first.containsAll(last)).isFalse();
    assertThat(first).containsExactlyElementsIn(original).inOrder();
    assertThat(first.containsAll(original)).isTrue();
  }

  @Test
  public void deltaEncodingIsEquivalentToFullEncoding() throws Exception {
    var encoder = new SymbolicHistoryConstraints(mgrv);
    var h = new SymbolicHistory.Builder();
    var previous = h.build();
    // Exercise old-read/new-write and new-read/old-write interactions, RMW exclusions,
    // imported atomic sections, their completion, and new foreign events after completion.
    for (int i = 0; i < 12; i++) {
      String id = "w" + i;
      String actor = i % 2 == 0 ? "A" : "B";
      write(h, id, actor, "x", i);
      if (i > 0) {
        read(h, "r" + i, actor, "x", i - 1, "w" + (i - 1));
        h.order.add(new Order("r" + i, id));
      }
      if (i == 2) {
        h.atomicEnds.put(id, "");
      }
      if (i == 4) {
        h.atomicEnds.put("w2", id);
      }
      var current = h.build();
      var view = encoder.view(current, previous);
      var materialized = encoder.constraints(current, previous);
      assertThat(view).containsExactlyElementsIn(materialized).inOrder();
      assertThat(view.containsAll(materialized)).isTrue();
      var incremental = bmgrv.and(materialized);
      assertThat(solver.isUnsat(bmgrv.xor(incremental, checker.formula(current)))).isTrue();
      assertThat(checker.feasible(current, previous))
          .isEqualTo(!solver.isUnsat(checker.formula(current)));
      previous = current;
    }
  }

  @Test
  public void historySnapshotsRemainImmutableAndHaveStructuralIdentity() {
    var builder = new SymbolicHistory.Builder();
    write(builder, "w", "A", "x", 1);
    var first = builder.build();
    int originalHash = first.hashCode();
    builder.atomicEnds.put("w", "");
    write(builder, "later", "B", "y", 2);
    var second = builder.build();
    assertThat(first.writes()).hasSize(1);
    assertThat(first.atomicEnds()).isEmpty();
    assertThat(first.hashCode()).isEqualTo(originalHash);
    assertThat(second.writes()).hasSize(2);
    var copy = new SymbolicHistory.Builder(first);
    assertThat(copy.build()).isEqualTo(first);
    assertThat(copy.build().hashCode()).isEqualTo(originalHash);
    copy.steps.put("A/1", 7);
    assertThat(first.steps()).isEmpty();
    assertThat(copy.build()).isNotEqualTo(first);
  }

  private SymbolicHistory alternative(String source, int branch) {
    var h = new SymbolicHistory.Builder();
    write(h, "w0", "writer", "x", 0);
    write(h, "w1", "writer", "x", 1);
    h.order.add(new Order("w0", "w1"));
    h.event("r", "reader", "r", null);
    h.reads.put("r", new Read(new Access("r", "x", imgrv.makeVariable("read-value")), source));
    h.data.add(imgrv.equal(imgrv.makeVariable("branch"), imgrv.makeNumber(branch)));
    return h.build();
  }

  @Test
  public void combinedFormulaIsExactlyTheDisjunctionIncludingChoiceIdentity() throws Exception {
    var a = alternative("w0", 0);
    var b = alternative("w1", 1);
    var merged = SymbolicHistory.combine(java.util.List.of(a, b), mgrv);
    var aa = new SymbolicHistory.Builder(a);
    var bb = new SymbolicHistory.Builder(b);
    aa.alternatives = true;
    bb.alternatives = true;
    var expected = bmgrv.or(checker.formula(aa.build()), checker.formula(bb.build()));
    assertThat(solver.isUnsat(bmgrv.xor(expected, checker.formula(merged)))).isTrue();
    assertThat(checker.feasible(merged)).isTrue();
    var wrong = new SymbolicHistory.Builder(merged);
    wrong.data.add(imgrv.equal(imgrv.makeVariable("branch"), imgrv.makeNumber(0)));
    wrong.data.add(imgrv.equal(imgrv.makeVariable("read-value"), imgrv.makeNumber(1)));
    assertThat(checker.feasible(wrong.build(), merged)).isFalse();
  }

  @Test
  public void importingAFixedSourceKeepsOnlyItsCompatibleAlternative() throws Exception {
    var a = alternative("w0", 0);
    var b = alternative("w1", 1);
    var merged = SymbolicHistory.combine(java.util.List.of(a, b), mgrv);
    var narrowed = new SymbolicHistory.Builder(merged);
    assertThat(narrowed.include(a)).isTrue();
    assertThat(checker.feasible(narrowed.build(), merged)).isTrue();
    assertThat(narrowed.reads.get("r").sources()).containsExactly("w0");
    narrowed.data.add(imgrv.equal(imgrv.makeVariable("branch"), imgrv.makeNumber(1)));
    assertThat(checker.feasible(narrowed.build(), merged)).isFalse();
  }

  @Test
  public void lateWriteEliminatesOneAlternativeAndDeltaRemainsExact() throws Exception {
    var merged =
        SymbolicHistory.combine(
            java.util.List.of(alternative("w0", 0), alternative("w1", 1)), mgrv);
    var encoder = new SymbolicHistoryConstraints(mgrv);
    encoder.constraints(merged, SymbolicHistory.empty());
    assertThat(checker.feasible(merged)).isTrue();
    var later = new SymbolicHistory.Builder(merged);
    write(later, "w2", "other", "x", 2);
    later.order.add(new Order("w0", "w2"));
    later.order.add(new Order("w2", "w1"));
    later.order.add(new Order("w2", "r"));
    var extended = later.build();
    assertThat(checker.feasible(extended, merged)).isTrue();
    assertThat(
            solver.isUnsat(
                bmgrv.xor(
                    bmgrv.and(encoder.constraints(extended, merged)), checker.formula(extended))))
        .isTrue();
    later.data.add(imgrv.equal(imgrv.makeVariable("branch"), imgrv.makeNumber(0)));
    assertThat(checker.feasible(later.build(), extended)).isFalse();
    assertThat(checker.witness(extended).stream().anyMatch(line -> line.contains("rf=w1")))
        .isTrue();
  }

  @Test(expected = IllegalArgumentException.class)
  public void combiningDifferentEventSetsIsRejected() {
    var a = alternative("w0", 0);
    var b = new SymbolicHistory.Builder(alternative("w1", 1));
    b.event("extra", "writer", "extra", null);
    SymbolicHistory.combine(java.util.List.of(a, b.build()), mgrv);
  }

  @Test
  public void mergingPreservesCorrelationBetweenDifferentReadsAndImports() throws Exception {
    var a = new SymbolicHistory.Builder(alternative("w0", 0));
    var b = new SymbolicHistory.Builder(alternative("w1", 1));
    a.event("r2", "reader", "r2", "r");
    b.event("r2", "reader", "r2", "r");
    var access = new Access("r2", "x", imgrv.makeVariable("second-read"));
    a.reads.put("r2", new Read(access, "w0"));
    b.reads.put("r2", new Read(access, "w1"));
    var merged = SymbolicHistory.combine(java.util.List.of(a.build(), b.build()), mgrv);
    assertThat(checker.feasible(merged)).isTrue();
    var crossed = new SymbolicHistory.Builder(merged);
    crossed.data.add(imgrv.equal(imgrv.makeVariable("read-value"), imgrv.makeNumber(0)));
    crossed.data.add(imgrv.equal(imgrv.makeVariable("second-read"), imgrv.makeNumber(1)));
    assertThat(checker.feasible(crossed.build(), merged)).isFalse();
    // Equal source sets alone do not establish compatibility: joint guards still apply.
    var opposite =
        SymbolicHistory.combine(
            java.util.List.of(alternative("w0", 1), alternative("w1", 0)), mgrv);
    var imported = new SymbolicHistory.Builder(merged);
    assertThat(imported.include(opposite)).isTrue();
    assertThat(checker.feasible(imported.build(), merged)).isFalse();
  }

  @Test
  public void randomFixedSourceOrdersAgreeWithFullEncoding() throws Exception {
    var random = new java.util.Random(12214);
    for (int sample = 0; sample < 80; sample++) {
      var h = new SymbolicHistory.Builder();
      write(h, "w0", "A", "x", 0);
      write(h, "w1", "A", "x", 0);
      write(h, "w2", "B", "x", 0);
      read(h, "r0", "A", "x", 0, "w" + random.nextInt(3));
      read(h, "r1", "B", "x", 0, "w" + random.nextInt(3));
      var ids = java.util.List.of("w0", "w1", "w2", "r0", "r1");
      for (int edge = 0; edge < 5; edge++) {
        if (random.nextBoolean()) {
          h.order.add(new Order(ids.get(random.nextInt(5)), ids.get(random.nextInt(5))));
        }
      }
      if (sample % 3 == 0) {
        h.atomicEnds.put("w0", sample % 2 == 0 ? "w1" : "");
      }
      var history = h.build();
      assertThat(checker.feasible(history)).isEqualTo(!solver.isUnsat(checker.formula(history)));
    }
  }

  @Test
  public void dataThatMentionsClocksCannotBeSplitFromOrdering() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "w", "A", "x", 0);
    read(h, "r", "B", "x", 0, "w");
    h.data.add(
        imgrv.lessThan(imgrv.makeVariable("stm.clock.r"), imgrv.makeVariable("stm.clock.w")));
    assertThat(checker.feasible(h.build())).isFalse();
  }

  @Test
  public void graphBudgetExhaustionFallsBackToExactSmt() throws Exception {
    var h = new SymbolicHistory.Builder();
    // Independent disjunctions require more branch levels than the graph budget permits.
    for (int i = 0; i < 260; i++) {
      write(h, "w" + i, "A", "x" + i, 0);
      write(h, "u" + i, "B", "x" + i, 0);
      read(h, "r" + i, "C", "x" + i, 0, "w" + i);
    }
    var history = h.build();
    assertThat(SymbolicOrderGraph.check(history).satisfiable()).isNull();
    assertThat(SymbolicOrderGraph.checkBoundaries(history).satisfiable()).isNull();
    assertThat(checker.feasible(history)).isTrue();
  }

  private void checkBothOrderGraphs(SymbolicHistory history, boolean expected) throws Exception {
    assertThat(SymbolicOrderGraph.check(history).satisfiable()).isEqualTo(expected);
    assertThat(SymbolicOrderGraph.checkBoundaries(history).satisfiable()).isEqualTo(expected);
    assertThat(!solver.isUnsat(checker.formula(history))).isEqualTo(expected);
    assertThat(checker.feasible(history)).isEqualTo(expected);
  }

  @Test
  public void boundarySharesAllReadersAndStillRejectsALateInterveningWrite() throws Exception {
    var h = new SymbolicHistory.Builder();
    for (int i = 0; i < 4; i++) {
      write(h, "w" + i, "A", "x", 0);
    }
    for (int i = 0; i < 40; i++) {
      read(h, "r" + i, "B", "x", 0, "w0");
    }
    var initial = h.build();
    checkBothOrderGraphs(initial, true);
    assertThat(SymbolicOrderGraph.check(initial).memoryChoices()).isEqualTo(120);
    var compact = SymbolicOrderGraph.checkBoundaries(initial);
    assertThat(compact.memoryChoices()).isEqualTo(3);
    assertThat(compact.boundaries()).isEqualTo(1);
    var effect = new SymbolicHistory.Builder();
    write(effect, "late", "C", "x", 0);
    effect.order.add(new Order("w0", "late"));
    effect.order.add(new Order("late", "r39"));
    assertThat(h.include(effect.build())).isTrue();
    checkBothOrderGraphs(h.build(), false);
  }

  @Test
  public void boundaryDoesNotFixWriteOrderAcrossQueries() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "a", "A", "x", 0);
    write(h, "b", "B", "x", 0);
    read(h, "ra", "A", "x", 0, "a");
    read(h, "rb", "B", "x", 0, "b");
    checkBothOrderGraphs(h.build(), true);
    var first = new SymbolicHistory.Builder(h.build());
    first.order.add(new Order("ra", "b"));
    checkBothOrderGraphs(first.build(), true);
    var second = new SymbolicHistory.Builder(h.build());
    second.order.add(new Order("rb", "a"));
    checkBothOrderGraphs(second.build(), true);
    first.order.add(new Order("rb", "a"));
    checkBothOrderGraphs(first.build(), false);
  }

  @Test
  public void boundaryKeepsRmwIndivisibleWithoutRejectingItsOwnWrite() throws Exception {
    var h = new SymbolicHistory.Builder();
    write(h, "w", "A", "x", 0);
    write(h, "rmw", "B", "x", 0);
    read(h, "rmw", "B", "x", 0, "w");
    read(h, "old", "C", "x", 0, "w");
    read(h, "new", "C", "x", 0, "rmw");
    checkBothOrderGraphs(h.build(), true);
    var delayed = new SymbolicHistory.Builder(h.build());
    delayed.order.add(new Order("rmw", "old"));
    checkBothOrderGraphs(delayed.build(), false);
    write(h, "u", "D", "x", 0);
    h.order.add(new Order("w", "u"));
    h.order.add(new Order("u", "rmw"));
    checkBothOrderGraphs(h.build(), false);
  }

  @Test
  public void writesWithoutOrdinaryReadersNeedNoBoundaryChoices() throws Exception {
    var h = new SymbolicHistory.Builder();
    for (int i = 0; i < 20; i++) {
      write(h, "w" + i, "A", "x", 0);
    }
    checkBothOrderGraphs(h.build(), true);
    var result = SymbolicOrderGraph.checkBoundaries(h.build());
    assertThat(result.boundaries()).isEqualTo(0);
    assertThat(result.memoryChoices()).isEqualTo(0);
  }

  @Test
  public void randomBoundaryOrdersIncludingRmwAndAtomicsAgreeWithFullEncoding() throws Exception {
    var random = new java.util.Random(1221402);
    for (int sample = 0; sample < 240; sample++) {
      var h = new SymbolicHistory.Builder();
      for (int i = 0; i < 6; i++) {
        write(h, "w" + i, "T" + (i % 3), i < 3 ? "x" : "y", 0);
      }
      for (int i = 0; i < 8; i++) {
        int source = random.nextInt(6);
        read(h, "r" + i, "T" + (i % 3), source < 3 ? "x" : "y", 0, "w" + source);
      }
      if (sample % 2 == 0) {
        read(h, "w2", "T2", "x", 0, "w" + random.nextInt(2));
      }
      if (sample % 5 == 0) {
        read(h, "w5", "T2", "y", 0, "w3");
      }
      var ids = new java.util.ArrayList<>(h.events.keySet());
      for (int edge = 0; edge < 10; edge++) {
        if (random.nextBoolean()) {
          h.order.add(
              new Order(ids.get(random.nextInt(ids.size())), ids.get(random.nextInt(ids.size()))));
        }
      }
      if (sample % 3 == 0) {
        h.atomicEnds.put("w0", sample % 2 == 0 ? "w1" : "");
      }
      var history = h.build();
      boolean exact = !solver.isUnsat(checker.formula(history));
      checkBothOrderGraphs(history, exact);
    }
  }
}

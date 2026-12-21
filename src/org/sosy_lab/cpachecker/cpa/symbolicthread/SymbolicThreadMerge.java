// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;
import org.sosy_lab.cpachecker.core.interfaces.AbstractDomain;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.MergeOperator;
import org.sosy_lab.cpachecker.core.interfaces.Precision;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Kind;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Publication;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadTransfer.Effect;
import org.sosy_lab.cpachecker.exceptions.CPAException;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;

/**
 * Guarded joins at completed lock acquisitions and at the public effect boundary. Only the joined
 * state remembers its direct disjuncts for stop and idempotence. Normal transfer consumes the
 * symbolic union, without enumerating the members.
 */
final class SymbolicThreadMerge implements MergeOperator, AbstractDomain {
  private final AbstractDomain base;
  private final FormulaManagerView fmgr;
  private final boolean locks;
  private final boolean publications;
  private long lockJoins, publicationJoins, memberHits;
  private int maxWidth;

  SymbolicThreadMerge(
      AbstractDomain pBase, FormulaManagerView pFmgr, boolean pLocks, boolean pPublications) {
    base = pBase;
    fmgr = pFmgr;
    locks = pLocks;
    publications = pPublications;
  }

  private static boolean acquired(SymbolicThreadState s) {
    var write = s.history().writes().get(s.last());
    return write != null
        && write.location().startsWith("mutex:")
        && s.heldLocks().contains(write.location())
        && s.history().reads().containsKey(s.last())
        && s.atomicStack().isEmpty()
        && s.pendingWrites().isEmpty();
  }

  private boolean matches(SymbolicThreadModularState a, SymbolicThreadModularState b) {
    if (a.kind() != b.kind() || a.isTarget() || b.isTarget()) {
      return false;
    }
    var x = a.local();
    var y = b.local();
    if (locks && a.kind() == Kind.RUN) {
      return acquired(x)
          && acquired(y)
          && x.withHistory(SymbolicHistory.empty()).equals(y.withHistory(SymbolicHistory.empty()));
    }
    if (publications
        && a.kind() == Kind.PROJECTION
        && a.publications().size() == 1
        && b.publications().size() == 1) {
      // Only a single, fully published write. Leave exit, join and atomic batches alone.
      var p = a.publications().get(0);
      var q = b.publications().get(0);
      return p.key().equals(q.key())
          && p.effect().event().equals(q.effect().event())
          && x.history().writes().containsKey(p.effect().event())
          && y.history().writes().containsKey(q.effect().event())
          && x.history().equals(p.effect().history())
          && y.history().equals(q.effect().history())
          && x.actor().equals(y.actor())
          && x.node().equals(y.node())
          && x.step() == y.step();
    }
    return false;
  }

  private static Set<SymbolicHistory> members(SymbolicThreadModularState state) {
    return state.disjuncts().isEmpty() ? Set.of(state.local().history()) : state.disjuncts();
  }

  @Override
  public AbstractState merge(AbstractState first, AbstractState second, Precision precision) {
    if (!(first instanceof SymbolicThreadModularState a)
        || !(second instanceof SymbolicThreadModularState b)
        || !matches(a, b)) {
      return second;
    }
    var left = a.local().history();
    var right = b.local().history();
    if (left.equals(right)
        || members(b).containsAll(members(a))
        || !left.skeleton().equals(right.skeleton())) {
      return second;
    }
    var union = new LinkedHashSet<>(members(b));
    union.addAll(members(a));
    var history = SymbolicHistory.combine(List.copyOf(union), fmgr);
    var local = b.local().withHistory(history);
    List<Publication> effects = List.of();
    if (b.kind() == Kind.PROJECTION) {
      var publication = b.publications().get(0);
      effects =
          List.of(
              new Publication(
                  publication.key(), new Effect(publication.effect().event(), history)));
      publicationJoins++;
    } else {
      lockJoins++;
    }
    maxWidth = Math.max(maxWidth, union.size());
    return new SymbolicThreadModularState(
        b.kind(), local, null, effects, List.of(), null, null, union);
  }

  @Override
  public boolean isLessOrEqual(AbstractState first, AbstractState second)
      throws CPAException, InterruptedException {
    if (first instanceof SymbolicThreadModularState a
        && second instanceof SymbolicThreadModularState b
        && !b.disjuncts().isEmpty()
        && matches(a, b)
        && members(b).containsAll(members(a))) {
      memberHits++;
      return true;
    }
    return base.isLessOrEqual(first, second);
  }

  @Override
  public AbstractState join(AbstractState a, AbstractState b)
      throws CPAException, InterruptedException {
    return base.join(a, b);
  }

  String passStatistics() {
    return " lock_merges="
        + lockJoins
        + " publication_merges="
        + publicationJoins
        + " largest_merge="
        + maxWidth;
  }

  void restart() {
    lockJoins = publicationJoins = memberHits = 0;
    maxWidth = 0;
  }

  void printStatistics(PrintStream out) {
    out.println("Post-lock merges:                " + lockJoins);
    out.println("Publication merges:              " + publicationJoins);
    out.println("Merged member coverage hits:     " + memberHits);
    out.println("Largest merged disjunction:      " + maxWidth);
  }
}

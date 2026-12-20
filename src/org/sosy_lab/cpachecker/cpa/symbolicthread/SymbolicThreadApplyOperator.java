// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.ArrayList;
import java.util.List;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.core.interfaces.AbstractEdge;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.ApplyOperator;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Read;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Kind;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Pending;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Resolved;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadTransfer.Effect;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;

/** Match pending access markers with projections using CPALockator's ordinary ApplyOperator. */
final class SymbolicThreadApplyOperator implements ApplyOperator {
  private final FormulaManagerView fmgr;
  private long pairs;
  private long matching;
  private long compatible;
  private long prefixCovered;
  private long publicProjections;

  SymbolicThreadApplyOperator(FormulaManagerView pFmgr) {
    fmgr = pFmgr;
  }

  /** Repeated calls return equivalent results; ordinary successor coverage handles duplicates. */
  @Override
  public AbstractState apply(AbstractState receiver, AbstractState projection) {
    pairs++;
    var state = (SymbolicThreadModularState) receiver;
    var effect = (SymbolicThreadModularState) projection;
    if (state.kind() != Kind.PENDING || effect.kind() != Kind.PROJECTION) {
      return null;
    }
    Pending pending = state.pending();
    List<Resolved> choices = new ArrayList<>();
    for (var publication : effect.publications()) {
      if (!pending.key().equals(publication.key())) {
        continue;
      }
      matching++;
      if (pending.read() != null
          && pending.prefix().writes().containsKey(publication.effect().event())
          && containsHistory(pending.prefix(), publication.effect().history())) {
        // The local transfer supplies the identical composed history and source.
        // Do not separately propagate its public copy; this also preserves batch combination.
        prefixCovered++;
        continue;
      }
      var history = compatible(pending, publication.effect(), fmgr);
      if (history != null) {
        compatible++;
        choices.add(new Resolved(publication.effect(), history));
      }
    }
    return choices.isEmpty()
        ? null
        : new SymbolicThreadModularState(
            Kind.APPLIED, state.local(), pending, List.of(), choices, null);
  }

  @Override
  public AbstractState project(AbstractState parent, AbstractState child) {
    var state = (SymbolicThreadModularState) parent;
    if (state.kind() != Kind.EMIT || state.publications().isEmpty()) {
      return null;
    }
    publicProjections++;
    return new SymbolicThreadModularState(
        Kind.PROJECTION, state.local(), null, state.publications(), List.of(), null);
  }

  @Override
  public AbstractState project(AbstractState parent, AbstractState child, AbstractEdge edge) {
    return project(parent, child);
  }

  @Override
  public AbstractState createCompositeProjection(
      List<AbstractState> states, List<AbstractEdge> edges) {
    return null; // Atomic publication is already delayed until the full interval closes.
  }

  @Override
  public boolean isInvariantToEffects(AbstractState state) {
    return ((SymbolicThreadModularState) state).kind() != Kind.PENDING;
  }

  @Override
  public boolean canBeAnythingApplied(AbstractState state) {
    return !isInvariantToEffects(state);
  }

  static @Nullable SymbolicHistory compatible(
      Pending pending, Effect effect, FormulaManagerView fmgr) {
    // Distinct constant cells often share a type region. Avoid importing their
    // histories when the formula manager can already disprove address equality.
    if (pending.read() != null && pending.read().address() != null) {
      var candidate = effect.history().writes().get(effect.event());
      if (candidate == null
          || fmgr.getBooleanFormulaManager()
              .isFalse(SymbolicReadEncoding.sameAddress(fmgr, pending.read(), candidate))) {
        return null;
      }
    }
    var history = new SymbolicHistory.Builder(pending.prefix());
    if (!history.include(effect.history())) {
      return null;
    }
    if (pending.read() != null) {
      var write = history.writes.get(effect.event());
      if (write == null
          || !write.location().equals(pending.key())
          || (write.address() == null) != (pending.read().address() == null)
          || !fmgr.getFormulaType(write.value()).equals(fmgr.getFormulaType(pending.read().value()))
          || !history.includeRead(new Read(pending.read(), effect.event()))) {
        return null;
      }
    }
    return history.build();
  }

  private static boolean containsHistory(SymbolicHistory prefix, SymbolicHistory effect) {
    return (prefix.alternatives() || !effect.alternatives())
        && prefix.events().entrySet().containsAll(effect.events().entrySet())
        && prefix.writes().entrySet().containsAll(effect.writes().entrySet())
        && prefix.reads().entrySet().containsAll(effect.reads().entrySet())
        && prefix.steps().entrySet().containsAll(effect.steps().entrySet())
        && prefix.atomicEnds().entrySet().containsAll(effect.atomicEnds().entrySet())
        && prefix.order().containsAll(effect.order())
        && prefix.data().containsAll(effect.data());
  }

  void printStatistics(java.io.PrintStream out) {
    out.println("State-projection pairs:           " + pairs);
    out.println("Matching effect keys:             " + matching);
    out.println("Structurally compatible effects:  " + compatible);
    out.println("Effects already in local prefix:  " + prefixCovered);
    out.println("Public effect projections:        " + publicProjections);
  }
}

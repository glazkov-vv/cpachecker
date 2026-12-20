// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.Collection;
import java.util.function.Predicate;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.cfa.model.CFAEdge;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.Precision;
import org.sosy_lab.cpachecker.core.interfaces.TransferRelation;
import org.sosy_lab.cpachecker.exceptions.CPATransferException;

/**
 * Optional transfer adapter: an untracked ordinary read consumes TOP memory, without enumerating
 * writes. The underlying C/SSA encoder already placed a fresh value on the operand stack. An
 * optional coarse pass also defers the source of a mutex acquisition, retaining the local ownership
 * check. Joins and atomic dependencies always keep their exact effect protocol. Optional source
 * projection is a separate precision-adjustment policy with this adapter as its precondition.
 */
final class SymbolicMemoryAbstraction implements TransferRelation {
  private final TransferRelation delegate;
  private final Predicate<String> tracked;
  private final @Nullable SymbolicWriteCatalogue catalogue;
  private boolean deferMutex;
  private long abstractReads, abstractLocks;

  SymbolicMemoryAbstraction(TransferRelation pDelegate) {
    this(pDelegate, SymbolicPathPrecision::event);
  }

  SymbolicMemoryAbstraction(TransferRelation pDelegate, Predicate<String> pTracked) {
    this(pDelegate, pTracked, false);
  }

  SymbolicMemoryAbstraction(
      TransferRelation pDelegate, Predicate<String> pTracked, boolean pDeferMutex) {
    this(pDelegate, pTracked, pDeferMutex, null);
  }

  SymbolicMemoryAbstraction(
      TransferRelation pDelegate,
      Predicate<String> pTracked,
      boolean pDeferMutex,
      @Nullable SymbolicWriteCatalogue pCatalogue) {
    catalogue = pCatalogue;
    deferMutex = pDeferMutex;
    delegate = pDelegate;
    tracked = pTracked;
  }

  AbstractState abstractSuccessor(AbstractState successor) {
    if (!(successor instanceof SymbolicThreadModularState state)
        || state.kind() != SymbolicThreadModularState.Kind.PENDING
        || state.pending().read() == null
        || (!deferMutex && state.pending().key().startsWith("mutex:"))) {
      return successor;
    }
    var pending = state.pending();
    var demand = catalogue == null ? null : catalogue.missing(pending.read());
    if (demand == null && tracked.test(pending.read().event())) {
      return successor;
    }
    var e = pending.execution();
    // A deferred source is not a concrete witness. Recovery will request this read's CFA site
    // before allowing FALSE. Metadata follows both local and published causal ancestry.
    var history = SymbolicPathTrace.deferRead(pending.prefix(), pending.read().event(), demand);
    if (pending.key().startsWith("mutex:")) {
      abstractLocks++;
    } else {
      abstractReads++;
    }
    return SymbolicThreadModularState.instruction(
        new SymbolicThreadExecution(
            e.source(),
            e.edge(),
            e.pc() + 1,
            e.current().withHistory(history),
            e.values(),
            e.toPublish(),
            e.completedAtomics(),
            e.child(),
            e.eventIndex(),
            e.freshIndex(),
            e.group()));
  }

  @Override
  public Collection<? extends AbstractState> getAbstractSuccessors(AbstractState state, Precision p)
      throws CPATransferException, InterruptedException {
    return delegate.getAbstractSuccessors(state, p).stream().map(this::abstractSuccessor).toList();
  }

  @Override
  public Collection<? extends AbstractState> getAbstractSuccessorsForEdge(
      AbstractState state, Precision p, CFAEdge edge)
      throws CPATransferException, InterruptedException {
    return delegate.getAbstractSuccessorsForEdge(state, p, edge).stream()
        .map(this::abstractSuccessor)
        .toList();
  }

  long abstractLocks() {
    return abstractLocks;
  }

  void restart(boolean pDeferMutex) {
    deferMutex = pDeferMutex;
    abstractLocks = abstractReads = 0;
  }

  void printStatistics(PrintStream out) {
    out.println("Reads using abstract TOP memory:  " + abstractReads);
    out.println("Deferred mutex acquisitions:     " + abstractLocks);
  }
}

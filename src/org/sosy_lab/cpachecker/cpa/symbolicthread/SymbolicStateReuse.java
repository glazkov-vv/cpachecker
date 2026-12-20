// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.core.reachedset.ReachedSet;
import org.sosy_lab.cpachecker.cpa.arg.ARGState;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Kind;

/** Reuse immutable local states, never the old ARG's coverage or effect dependencies. */
final class SymbolicStateReuse {
  private final Map<SymbolicThreadExecution, SymbolicThreadModularState> successors =
      new HashMap<>();
  private int prefixSize;
  private long hits;

  /** Index only the immediately preceding pass. No cost on a one-pass proof. */
  void prepare(ReachedSet reached, SymbolicThreadTransfer transfer) throws InterruptedException {
    successors.clear();
    hits = 0;
    for (var state : reached) {
      if (Thread.interrupted()) {
        throw new InterruptedException();
      }
      if (!(state instanceof ARGState arg)
          || !(arg.getWrappedState() instanceof SymbolicThreadModularState before)
          || before.kind() != Kind.INSTRUCTION
          || before.execution().child() != null
          || arg.getChildren().size() != 1
          || !transfer.localInstruction(before.execution())) {
        continue;
      }
      var child = arg.getChildren().iterator().next();
      if (child.getWrappedState() instanceof SymbolicThreadModularState after
          && after.kind() == Kind.INSTRUCTION
          && after.execution().child() == null
          && after.execution().pc() == before.execution().pc() + 1
          && after.execution().edge() == before.execution().edge()
          && after.local().history().trace() == before.local().history().trace()
          && after.local().history().equals(before.local().history())) {
        successors.put(before.execution(), after);
      }
    }
  }

  @Nullable SymbolicThreadModularState lookup(SymbolicThreadExecution input) {
    if (successors.isEmpty() || input.child() != null) {
      return null;
    }
    var result = successors.get(input);
    if (result == null || result.execution().edge() != input.edge()) {
      return null;
    }
    hits++;
    var output = result.execution();
    // Equality deliberately ignores trace metadata. Even when the abstract histories match,
    // a different producer or branch may be responsible for this particular occurrence.
    if (output.source() == input.source()
        && output.current().history() == input.current().history()) {
      return result;
    }
    return SymbolicThreadModularState.instruction(
        new SymbolicThreadExecution(
            input.source(),
            input.edge(),
            output.pc(),
            output.current().withHistory(input.current().history()),
            output.values(),
            output.toPublish(),
            output.completedAtomics(),
            null,
            output.eventIndex(),
            output.freshIndex(),
            output.group()));
  }

  /**
   * Retain a deterministic prefix up to the first changed site, abstraction cut, branch, or
   * communication. Rewrap its immutable states to drop all links to the old suffix. The last
   * retained state is the sole waitlist entry, just as in a fresh traversal of this chain.
   */
  void restart(
      ReachedSet reached,
      SymbolicThreadPrecision previous,
      SymbolicThreadPrecision next,
      SymbolicThreadTransfer transfer)
      throws InterruptedException {
    prepare(reached, transfer);
    var arg = (ARGState) reached.getFirstState();
    var current = (SymbolicThreadModularState) arg.getWrappedState();
    List<SymbolicThreadModularState> prefix = new ArrayList<>();
    prefix.add(current);
    while (arg.getChildren().size() == 1) {
      var child = arg.getChildren().iterator().next();
      if (child.getParents().size() != 1
          || !reached.contains(child)
          || !(child.getWrappedState() instanceof SymbolicThreadModularState successor)
          || !transfer.retainPrefixStep(current, successor, previous)) {
        break;
      }
      prefix.add(successor);
      current = successor;
      arg = child;
    }
    prefixSize = prefix.size();
    reached.clear();
    ARGState parent = null;
    for (int i = 0; i < prefixSize; i++) {
      var fresh = new ARGState(prefix.get(i), parent);
      if (i + 1 == prefixSize) {
        reached.add(fresh, next);
      } else {
        fresh.markExpanded();
        reached.addNoWaitlist(fresh, next);
      }
      parent = fresh;
    }
  }

  String statistics() {
    return " prefix_states=" + prefixSize + " reused_instructions=" + hits;
  }
}

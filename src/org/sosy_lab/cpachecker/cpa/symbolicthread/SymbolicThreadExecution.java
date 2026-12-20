// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import com.google.common.collect.ImmutableSet;
import java.util.List;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.cfa.model.CFAEdge;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadState.Value;

/**
 * Immutable instruction position, symbolic operand stack, and partial execution of one CFA edge.
 */
record SymbolicThreadExecution(
    SymbolicThreadState source,
    CFAEdge edge,
    int pc,
    SymbolicThreadState current,
    List<Value> values,
    Set<String> toPublish,
    Set<String> completedAtomics,
    @Nullable SymbolicThreadState child,
    int eventIndex,
    int freshIndex,
    @Nullable EvaluationGroup group) {
  // Save the incoming predecessor and the tails of completed siblings across pending
  // reads. A nested group belongs to one operand of its enclosing group.
  record EvaluationGroup(String start, List<String> ends, @Nullable EvaluationGroup parent) {}

  SymbolicThreadExecution(
      SymbolicThreadState source,
      CFAEdge edge,
      int pc,
      SymbolicThreadState current,
      List<Value> values,
      Set<String> toPublish,
      Set<String> completedAtomics,
      @Nullable SymbolicThreadState child,
      int eventIndex,
      int freshIndex) {
    this(
        source,
        edge,
        pc,
        current,
        values,
        toPublish,
        completedAtomics,
        child,
        eventIndex,
        freshIndex,
        null);
  }

  SymbolicThreadExecution {
    values = List.copyOf(values);
    toPublish = ImmutableSet.copyOf(toPublish);
    completedAtomics = ImmutableSet.copyOf(completedAtomics);
  }

  SymbolicThreadExecution withHistory(SymbolicHistory history) {
    return new SymbolicThreadExecution(
        source,
        edge,
        pc,
        current.withHistory(history),
        values,
        toPublish,
        completedAtomics,
        child,
        eventIndex,
        freshIndex,
        group);
  }
}

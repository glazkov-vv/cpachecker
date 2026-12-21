// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.List;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.cfa.model.CFAEdge;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.core.defaults.EmptyEdge;
import org.sosy_lab.cpachecker.core.defaults.WrapperCFAEdge;
import org.sosy_lab.cpachecker.core.interfaces.AbstractEdge;
import org.sosy_lab.cpachecker.core.interfaces.AbstractStateWithEdge;
import org.sosy_lab.cpachecker.core.interfaces.AbstractStateWithLocation;
import org.sosy_lab.cpachecker.core.interfaces.Partitionable;
import org.sosy_lab.cpachecker.core.interfaces.Targetable;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Access;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadTransfer.Effect;

/** Explicit program, pending-access, publication, and application phases for ThreadModularCPA. */
record SymbolicThreadModularState(
    Kind kind,
    SymbolicThreadState local,
    @Nullable Pending pending,
    List<Publication> publications,
    List<Resolved> resolved,
    @Nullable SymbolicThreadState child,
    @Nullable SymbolicThreadExecution execution,
    Set<SymbolicHistory> disjuncts)
    implements AbstractStateWithLocation, AbstractStateWithEdge, Partitionable, Targetable {
  enum Kind {
    RUN,
    INSTRUCTION,
    PENDING,
    APPLIED,
    EMIT,
    PROJECTION,
    DONE
  }

  /** A read or synchronization instruction awaiting a source; no partial Java evaluation. */
  record Pending(SymbolicThreadExecution execution, String key, @Nullable Access read) {
    SymbolicThreadState source() {
      return execution.source();
    }

    CFAEdge edge() {
      return execution.edge();
    }

    SymbolicHistory prefix() {
      return execution.current().history();
    }
  }

  record Publication(String key, Effect effect) {}

  /** Application has already imported and structurally checked the complete source history. */
  record Resolved(Effect effect, SymbolicHistory history) {}

  SymbolicThreadModularState {
    publications = List.copyOf(publications);
    resolved = List.copyOf(resolved);
    disjuncts = com.google.common.collect.ImmutableSet.copyOf(disjuncts);
  }

  SymbolicThreadModularState(
      Kind kind,
      SymbolicThreadState local,
      @Nullable Pending pending,
      List<Publication> publications,
      List<Resolved> resolved,
      @Nullable SymbolicThreadState child,
      @Nullable SymbolicThreadExecution execution) {
    this(kind, local, pending, publications, resolved, child, execution, Set.of());
  }

  SymbolicThreadModularState(
      Kind kind,
      SymbolicThreadState local,
      @Nullable Pending pending,
      List<Publication> publications,
      List<Resolved> resolved,
      @Nullable SymbolicThreadState child) {
    this(kind, local, pending, publications, resolved, child, null);
  }

  static SymbolicThreadModularState instruction(SymbolicThreadExecution execution) {
    return new SymbolicThreadModularState(
        Kind.INSTRUCTION, execution.current(), null, List.of(), List.of(), null, execution);
  }

  static SymbolicThreadModularState run(SymbolicThreadState local) {
    return new SymbolicThreadModularState(Kind.RUN, local, null, List.of(), List.of(), null);
  }

  static SymbolicThreadModularState pending(Pending pending) {
    return new SymbolicThreadModularState(
        Kind.PENDING, pending.execution().current(), pending, List.of(), List.of(), null);
  }

  static SymbolicThreadModularState emit(
      SymbolicThreadState local,
      List<Publication> publications,
      @Nullable SymbolicThreadState child) {
    return new SymbolicThreadModularState(Kind.EMIT, local, null, publications, List.of(), child);
  }

  SymbolicThreadModularState done() {
    return new SymbolicThreadModularState(Kind.DONE, local, null, List.of(), List.of(), null);
  }

  @Override
  public CFANode getLocationNode() {
    return local.node();
  }

  @Override
  public AbstractEdge getAbstractEdge() {
    return kind == Kind.PENDING ? new WrapperCFAEdge(pending.edge()) : EmptyEdge.getInstance();
  }

  @Override
  public boolean isProjection() {
    return kind == Kind.PROJECTION;
  }

  @Override
  public boolean hasEmptyEffect() {
    return publications.isEmpty();
  }

  @Override
  public Object getPartitionKey() {
    return List.of(
        kind,
        local.actor(),
        local.node(),
        kind == Kind.RUN ? SymbolicLocalCoverage.partitionStep(local) : local.step(),
        pending == null ? "" : pending.key(),
        execution != null ? execution.pc() : pending != null ? pending.execution().pc() : -1);
  }

  @Override
  public boolean isTarget() {
    return (kind == Kind.RUN || kind == Kind.EMIT) && local.target();
  }

  @Override
  public Set<TargetInformation> getTargetInformation() {
    return isTarget() ? local.getTargetInformation() : Set.of();
  }
}

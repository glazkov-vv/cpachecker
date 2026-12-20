// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.List;
import java.util.Map;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionSummaryEdge;
import org.sosy_lab.cpachecker.cfa.types.c.CType;
import org.sosy_lab.cpachecker.core.defaults.SimpleTargetInformation;
import org.sosy_lab.cpachecker.core.interfaces.AbstractStateWithLocation;
import org.sosy_lab.cpachecker.core.interfaces.Partitionable;
import org.sosy_lab.cpachecker.core.interfaces.Targetable;
import org.sosy_lab.java_smt.api.BitvectorFormula;

record SymbolicThreadState(
    String actor,
    CFANode node,
    int step,
    Map<String, Value> locals,
    List<CFunctionSummaryEdge> stack,
    Map<String, String> handles,
    Set<String> heldLocks,
    List<String> atomicStack,
    Set<String> pendingWrites,
    String last,
    SymbolicHistory history,
    @Nullable Value returned,
    boolean target,
    boolean exited)
    implements AbstractStateWithLocation, Targetable, Partitionable {

  SymbolicThreadState withHistory(SymbolicHistory replacement) {
    return new SymbolicThreadState(
        actor,
        node,
        step,
        locals,
        stack,
        handles,
        heldLocks,
        atomicStack,
        pendingWrites,
        last,
        replacement,
        returned,
        target,
        exited);
  }

  record Value(BitvectorFormula formula, CType type) {}

  @Override
  public Object getPartitionKey() {
    return List.of(actor, node, SymbolicLocalCoverage.partitionStep(this));
  }

  @Override
  public CFANode getLocationNode() {
    return node;
  }

  @Override
  public boolean isTarget() {
    return target;
  }

  @Override
  public Set<TargetInformation> getTargetInformation() {
    return target
        ? Set.of(SimpleTargetInformation.create("__VERIFIER_error reachability"))
        : Set.of();
  }
}

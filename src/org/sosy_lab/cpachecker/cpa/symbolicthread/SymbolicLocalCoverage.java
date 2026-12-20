// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import org.sosy_lab.cpachecker.core.defaults.formula.FormulaAbstractDomain;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.Formula;

/**
 * Alpha-invariant coverage at completed, communication-free cuts. This adapter does not rename
 * execution states or their replay traces. A history containing a shared access, synchronization,
 * or another actor remains in the ordinary history-sensitive domain.
 */
final class SymbolicLocalCoverage implements FormulaAbstractDomain.Adapter {
  private final FormulaManagerView fmgr;

  SymbolicLocalCoverage(FormulaManagerView pFmgr) {
    fmgr = pFmgr;
  }

  static boolean eligible(SymbolicThreadState state) {
    var h = state.history();
    return state.actor().equals("main")
        && !state.target()
        && !state.exited()
        && state.handles().isEmpty()
        && state.heldLocks().isEmpty()
        && state.atomicStack().isEmpty()
        && state.pendingWrites().isEmpty()
        && h.writes().isEmpty()
        && h.reads().isEmpty()
        && h.atomicEnds().isEmpty()
        && !h.alternatives()
        && h.events().values().stream()
            .allMatch(e -> e.actor().equals(state.actor()) && e.allocation() == null && !e.spawn());
  }

  /** Coarser candidate buckets do not themselves establish coverage. */
  static Object partitionStep(SymbolicThreadState state) {
    return eligible(state) ? "private-prefix" : state.step();
  }

  @Override
  public Optional<FormulaAbstractDomain.Summary> summary(AbstractState input) {
    SymbolicThreadState state;
    if (input instanceof SymbolicThreadState s) {
      state = s;
    } else if (input instanceof SymbolicThreadModularState s
        && s.kind() == SymbolicThreadModularState.Kind.RUN) {
      state = s.local();
    } else {
      return Optional.empty();
    }
    if (!eligible(state)) {
      return Optional.empty();
    }
    Map<Formula, Formula> names = new LinkedHashMap<>();
    Map<String, Object> types = new LinkedHashMap<>();
    for (var entry : state.locals().entrySet()) {
      var value = entry.getValue();
      if (!fmgr.extractVariables(value.formula()).containsValue(value.formula())) {
        return Optional.empty(); // Only adjusted SSA slots, never replace compound expressions.
      }
      var name =
          fmgr.makeVariable(
              fmgr.getFormulaType(value.formula()), "stm.cover.local." + entry.getKey());
      if (names.put(value.formula(), name) != null) {
        return Optional.empty(); // Aliases need an explicit equality in the abstract interface.
      }
      types.put(entry.getKey(), value.type().getCanonicalType());
    }
    Object returnType = "void";
    if (state.returned() != null) {
      var value = state.returned();
      if (!fmgr.extractVariables(value.formula()).containsValue(value.formula())) {
        return Optional.empty();
      }
      if (names.put(
              value.formula(),
              fmgr.makeVariable(fmgr.getFormulaType(value.formula()), "stm.cover.return"))
          != null) {
        return Optional.empty();
      }
      returnType = value.type().getCanonicalType();
    }
    var formula = fmgr.getBooleanFormulaManager().and(state.history().data());
    if (!names.keySet().containsAll(fmgr.extractVariables(formula).values())) {
      return Optional.empty(); // No hidden historical value may influence future behavior.
    }
    return Optional.of(
        new FormulaAbstractDomain.Summary(
            List.of(state.actor(), state.node(), state.stack(), Map.copyOf(types), returnType),
            List.of(fmgr.substitute(formula, names))));
  }
}

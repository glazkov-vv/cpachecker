// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.core.defaults.formula;

import java.util.List;
import java.util.Optional;
import org.sosy_lab.cpachecker.core.defaults.StopSepOperator;
import org.sosy_lab.cpachecker.core.interfaces.AbstractDomain;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.StopOperator;
import org.sosy_lab.cpachecker.exceptions.CPAException;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.SolverException;

/** Implication coverage for canonical formula summaries, usable with the standard stop-sep. */
public final class FormulaAbstractDomain implements AbstractDomain {
  /**
   * Context must include all non-formula information relevant to future transitions. Components are
   * checked independently, which also supports separately consumable effect summaries.
   */
  public record Summary(Object context, List<BooleanFormula> components) {
    public Summary {
      components = List.copyOf(components);
    }
  }

  @FunctionalInterface
  public interface Adapter {
    /** Empty disables implication coverage, e.g. before the formula has been abstracted. */
    Optional<Summary> summary(AbstractState state);
  }

  private final FormulaAbstraction abstraction;
  private final Adapter adapter;

  public FormulaAbstractDomain(FormulaAbstraction pAbstraction, Adapter pAdapter) {
    abstraction = pAbstraction;
    adapter = pAdapter;
  }

  public StopOperator stopOperator() {
    return new StopSepOperator(this);
  }

  @Override
  public AbstractState join(AbstractState first, AbstractState second) {
    // Arbitrary host metadata/provenance cannot safely be joined by this formula-only component.
    throw new UnsupportedOperationException("Use merge-sep or a CPA-specific metadata join");
  }

  @Override
  public boolean isLessOrEqual(AbstractState first, AbstractState second)
      throws CPAException, InterruptedException {
    if (first.equals(second)) {
      return true;
    }
    var left = adapter.summary(first);
    var right = adapter.summary(second);
    if (left.isEmpty() || right.isEmpty()) {
      return false;
    }
    var a = left.orElseThrow();
    var b = right.orElseThrow();
    if (!a.context().equals(b.context()) || a.components().size() != b.components().size()) {
      return false;
    }
    try {
      for (int i = 0; i < a.components().size(); i++) {
        if (!abstraction.implies(a.components().get(i), b.components().get(i))) {
          return false;
        }
      }
      return true;
    } catch (SolverException e) {
      throw new CPAException("Formula coverage failed", e);
    }
  }
}

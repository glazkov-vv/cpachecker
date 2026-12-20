// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.core.defaults.formula;

import com.google.common.base.Function;
import java.util.Map;
import java.util.Optional;
import org.sosy_lab.cpachecker.core.defaults.StaticPrecisionAdjustment;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.Precision;
import org.sosy_lab.cpachecker.core.interfaces.PrecisionAdjustment;
import org.sosy_lab.cpachecker.core.interfaces.PrecisionAdjustmentResult;
import org.sosy_lab.cpachecker.core.reachedset.UnmodifiableReachedSet;
import org.sosy_lab.cpachecker.exceptions.CPAException;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;
import org.sosy_lab.java_smt.api.SolverException;

/** Reusable abstraction-at-cutpoints CPA operator. State representation stays in the adapter. */
public final class FormulaPrecisionAdjustment implements PrecisionAdjustment {
  public record Request(
      BooleanFormula formula,
      Map<Formula, Formula> currentValues,
      FormulaPrecision precision,
      java.util.function.Function<BooleanFormula, AbstractState> rebuild) {
    public Request {
      currentValues = Map.copyOf(currentValues);
    }
  }

  @FunctionalInterface
  public interface Adapter {
    /** Empty means no abstraction at this state (e.g. a partial instruction or a target). */
    Optional<Request> prepare(AbstractState state, Precision precision)
        throws CPAException, InterruptedException;
  }

  @FunctionalInterface
  public interface ContextAdapter {
    /** The composite state is available for location, thread, or other companion CPA context. */
    Optional<Request> prepare(AbstractState state, Precision precision, AbstractState fullState)
        throws CPAException, InterruptedException;
  }

  private final FormulaAbstraction abstraction;
  private final ContextAdapter adapter;
  private final PrecisionAdjustment after;

  public FormulaPrecisionAdjustment(FormulaAbstraction pAbstraction, Adapter pAdapter) {
    this(pAbstraction, pAdapter, StaticPrecisionAdjustment.getInstance());
  }

  public FormulaPrecisionAdjustment(
      FormulaAbstraction pAbstraction, Adapter pAdapter, PrecisionAdjustment pAfter) {
    this(pAbstraction, (state, precision, fullState) -> pAdapter.prepare(state, precision), pAfter);
  }

  public FormulaPrecisionAdjustment(
      FormulaAbstraction pAbstraction, ContextAdapter pAdapter, PrecisionAdjustment pAfter) {
    abstraction = pAbstraction;
    adapter = pAdapter;
    after = pAfter;
  }

  @Override
  public Optional<PrecisionAdjustmentResult> prec(
      AbstractState state,
      Precision precision,
      UnmodifiableReachedSet reached,
      Function<AbstractState, AbstractState> projection,
      AbstractState fullState)
      throws CPAException, InterruptedException {
    var request = adapter.prepare(state, precision, fullState);
    AbstractState adjusted = state;
    if (request.isPresent()) {
      var input = request.orElseThrow();
      try {
        var result =
            abstraction.abstractFormula(
                input.formula(),
                input.currentValues(),
                input.precision().predicates(),
                input.precision().mode());
        if (abstraction.isFalse(result)) {
          return Optional.empty();
        }
        adjusted = input.rebuild().apply(result);
      } catch (SolverException e) {
        throw new CPAException("Formula abstraction failed", e);
      }
    }
    // Preserve independent policies such as breaking at a validated target.
    return after.prec(adjusted, precision, reached, projection, fullState);
  }
}

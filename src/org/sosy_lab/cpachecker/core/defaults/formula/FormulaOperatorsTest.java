// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.core.defaults.formula;

import static com.google.common.truth.Truth.assertThat;

import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.junit.Before;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.PrecisionAdjustment;
import org.sosy_lab.cpachecker.core.interfaces.PrecisionAdjustmentResult;
import org.sosy_lab.cpachecker.core.interfaces.PrecisionAdjustmentResult.Action;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction.Mode;
import org.sosy_lab.cpachecker.util.predicates.bdd.BDDManagerFactory;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;

/** A tiny host state demonstrates reuse without any program encoder or concurrency machinery. */
public class FormulaOperatorsTest extends SolverViewBasedTest0 {
  private record State(String context, List<BooleanFormula> formulas, boolean cut)
      implements AbstractState {}

  private FormulaAbstraction abstraction;

  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  @Before
  public void initAbstraction() throws Exception {
    abstraction =
        new FormulaAbstraction(
            solver,
            new BDDManagerFactory(config, logger).createRegionManager(),
            ShutdownNotifier.createDummy());
  }

  private FormulaPrecisionAdjustment operator(PrecisionAdjustment after) {
    return new FormulaPrecisionAdjustment(
        abstraction,
        (state, precision) -> {
          var s = (State) state;
          if (!s.cut()) {
            return Optional.empty();
          }
          Formula x = imgrv.makeVariable("x");
          Formula old = imgrv.makeVariable("old");
          return Optional.of(
              new FormulaPrecisionAdjustment.Request(
                  s.formulas().get(0),
                  Map.of(x, old),
                  (FormulaPrecision) precision,
                  formula -> new State(s.context(), List.of(formula), false)));
        },
        after);
  }

  private static PrecisionAdjustment continueAnalysis() {
    return (s, p, r, projection, full) ->
        Optional.of(new PrecisionAdjustmentResult(s, p, Action.CONTINUE));
  }

  private Optional<PrecisionAdjustmentResult> adjust(
      PrecisionAdjustment op, State state, FormulaPrecision precision) throws Exception {
    return op.prec(state, precision, null, s -> s, state);
  }

  private FormulaAbstractDomain domain() {
    return new FormulaAbstractDomain(
        abstraction,
        state -> {
          var s = (State) state;
          return s.cut()
              ? Optional.empty()
              : Optional.of(new FormulaAbstractDomain.Summary(s.context(), s.formulas()));
        });
  }

  @Test
  public void precisionAdjustmentUsesHostInterfaceAndPreservesBreakPolicy() throws Exception {
    var old = imgrv.makeVariable("old");
    var x = imgrv.makeVariable("x");
    var p = imgrv.greaterThan(x, imgrv.makeNumber(0));
    var precision = new FormulaPrecision(Mode.CARTESIAN, Set.of(p));
    var state = new State("location", List.of(imgrv.equal(old, imgrv.makeNumber(3))), true);
    var op =
        operator(
            (s, pr, r, projection, full) ->
                Optional.of(new PrecisionAdjustmentResult(s, pr, Action.BREAK)));
    var result = adjust(op, state, precision).orElseThrow();
    var projected = (State) result.abstractState();
    assertThat(projected.context()).isEqualTo("location");
    assertThat(projected.cut()).isFalse();
    assertThat(solver.isUnsat(bmgrv.xor(projected.formulas().get(0), p))).isTrue();
    assertThat(result.action()).isEqualTo(Action.BREAK);
    assertThat(result.precision()).isEqualTo(precision);
  }

  @Test
  public void operatorSkipsNonCutpointsAndRemovesBottom() throws Exception {
    var precision = new FormulaPrecision(Mode.BOOLEAN, Set.of());
    var op = operator(continueAnalysis());
    var untouched = new State("location", List.of(bmgrv.makeFalse()), false);
    assertThat(adjust(op, untouched, precision).orElseThrow().abstractState())
        .isSameInstanceAs(untouched);
    assertThat(adjust(op, new State("location", List.of(bmgrv.makeFalse()), true), precision))
        .isEmpty();
  }

  @Test
  public void stopUsesImplicationInTheCorrectDirectionAndSeparatesContexts() throws Exception {
    var x = imgrv.makeVariable("x");
    var zero = imgrv.equal(x, imgrv.makeNumber(0));
    var narrow = new State("a", List.of(zero), false);
    var broad = new State("a", List.of(bmgrv.makeTrue()), false);
    var precision = new FormulaPrecision(Mode.BOOLEAN, Set.of(zero));
    var d = domain();
    assertThat(d.stopOperator().stop(narrow, List.of(broad), precision)).isTrue();
    assertThat(d.stopOperator().stop(broad, List.of(narrow), precision)).isFalse();
    assertThat(d.isLessOrEqual(narrow, new State("b", broad.formulas(), false))).isFalse();
    assertThat(d.isLessOrEqual(narrow, new State("a", broad.formulas(), true))).isFalse();
  }

  @Test
  public void componentsCannotBorrowEachOthersConstraints() throws Exception {
    var zero = imgrv.equal(imgrv.makeVariable("x"), imgrv.makeNumber(0));
    var weakPublication = new State("a", List.of(zero, bmgrv.makeTrue()), false);
    var strongPublication = new State("a", List.of(zero, zero), false);
    assertThat(domain().isLessOrEqual(weakPublication, strongPublication)).isFalse();
    assertThat(domain().isLessOrEqual(strongPublication, weakPublication)).isTrue();
  }

  @Test
  public void refinementExtendsPrecisionImmutably() {
    var initial = new FormulaPrecision(Mode.BOOLEAN, Set.of());
    var p = imgrv.equal(imgrv.makeVariable("x"), imgrv.makeNumber(0));
    var refined = initial.addPredicates(List.of(p));
    assertThat(initial.predicates()).isEmpty();
    assertThat(refined.predicates()).containsExactly(p);
    assertThat(refined.addPredicates(List.of(p))).isSameInstanceAs(refined);
  }

  @Test
  public void scopedPrecisionUsesCompanionContextAndKeepsOuterPrecision() throws Exception {
    var x = imgrv.makeVariable("x");
    var predicate = imgrv.equal(x, imgrv.makeNumber(0));
    var empty = new FormulaPrecision(Mode.BOOLEAN, Set.of());
    var local = new java.util.LinkedHashSet<>(Set.of(predicate));
    var precision = new ScopedFormulaPrecision(empty, Map.of("selected", local));
    local.clear(); // The precision owns an immutable snapshot.
    var state = new State("symbolic", List.of(predicate), true);
    var companion = new State("selected", List.of(), false);
    var full = new org.sosy_lab.cpachecker.cpa.composite.CompositeState(List.of(state, companion));
    var op =
        new FormulaPrecisionAdjustment(
            abstraction,
            (part, pr, whole) -> {
              assertThat(whole).isSameInstanceAs(full);
              var context =
                  ((State)
                          ((org.sosy_lab.cpachecker.cpa.composite.CompositeState) whole)
                              .getWrappedStates()
                              .get(1))
                      .context();
              return Optional.of(
                  new FormulaPrecisionAdjustment.Request(
                      predicate,
                      Map.of(x, x),
                      ((ScopedFormulaPrecision) pr).at(context),
                      formula -> new State("symbolic", List.of(formula), false)));
            },
            continueAnalysis());
    var result = op.prec(state, precision, null, s -> s, full).orElseThrow();
    assertThat(result.precision()).isSameInstanceAs(precision);
    assertThat(
            solver.isUnsat(
                bmgrv.xor(((State) result.abstractState()).formulas().get(0), predicate)))
        .isTrue();
    assertThat(precision.at("elsewhere").predicates()).isEmpty();
  }
}

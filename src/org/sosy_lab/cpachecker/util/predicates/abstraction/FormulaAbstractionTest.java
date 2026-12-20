// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.util.predicates.abstraction;

import static com.google.common.truth.Truth.assertThat;
import static org.junit.Assert.assertThrows;

import java.util.List;
import java.util.Map;
import java.util.Set;
import org.junit.Before;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction.Mode;
import org.sosy_lab.cpachecker.util.predicates.bdd.BDDManagerFactory;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;

/** Tests only formulas: deliberately no dependency on a program encoder or symbolic CPA. */
public class FormulaAbstractionTest extends SolverViewBasedTest0 {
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

  private BitvectorFormula v(String name) {
    return mgrv.getBitvectorFormulaManager().makeVariable(8, name);
  }

  private BitvectorFormula n(int value) {
    return mgrv.getBitvectorFormulaManager().makeBitvector(8, value);
  }

  private BitvectorFormula add(BitvectorFormula a, int b) {
    return mgrv.getBitvectorFormulaManager().add(a, n(b));
  }

  private BooleanFormula eq(BitvectorFormula a, BitvectorFormula b) {
    return mgrv.makeEqual(a, b);
  }

  private void equivalent(BooleanFormula a, BooleanFormula b) throws Exception {
    assertThat(solver.isUnsat(bmgrv.xor(a, b))).isTrue();
  }

  @Test
  public void projectionSolvesSsaDefinitions() throws Exception {
    var a = v("old0");
    var b = v("old1");
    var c = v("old2");
    var x = v("x");
    var input = bmgrv.and(eq(a, n(0)), eq(b, add(a, 1)), eq(c, add(b, 1)));
    var result = abstraction.projectCurrent(input, Map.of(x, c));
    equivalent(result.formula(), eq(x, n(2)));
    assertThat(result.exact()).isTrue();
    assertThat(mgrv.extractVariableNames(result.formula())).containsExactly("x");
  }

  @Test
  public void projectionPreservesCurrentRelationsThroughOldVariable() throws Exception {
    var old = v("old");
    var a = v("a");
    var b = v("b");
    var x = v("x");
    var y = v("y");
    var result =
        abstraction.projectCurrent(bmgrv.and(eq(a, old), eq(b, add(old, 1))), Map.of(x, a, y, b));
    equivalent(result.formula(), eq(y, add(x, 1)));
    assertThat(result.exact()).isTrue();
  }

  @Test
  public void projectionDropsWholeDisjunction() throws Exception {
    var x = v("x");
    var old = v("old");
    var input = bmgrv.or(eq(x, n(1)), eq(old, n(2)));
    var result = abstraction.projectCurrent(input, Map.of(x, x));
    equivalent(result.formula(), bmgrv.makeTrue());
    assertThat(result.droppedConjuncts()).isGreaterThan(0);
    assertThat(abstraction.implies(input, result.formula())).isTrue();
  }

  @Test
  public void outputNamesDoNotCaptureOldValues() throws Exception {
    var x = v("x");
    var next = v("next");
    var result =
        abstraction.projectCurrent(bmgrv.and(eq(x, n(0)), eq(next, add(x, 1))), Map.of(x, next));
    equivalent(result.formula(), eq(x, n(1)));
  }

  @Test
  public void twoOutputsOfOneInputRetainAliasing() throws Exception {
    var x = v("x");
    var y = v("y");
    equivalent(
        abstraction.projectCurrent(bmgrv.makeTrue(), Map.of(x, v("old"), y, v("old"))).formula(),
        eq(x, y));
  }

  @Test
  public void compoundAndConstantCurrentTermsPreserveBitvectorWrap() throws Exception {
    var x = v("x");
    var y = v("y");
    var old = v("old");
    var result = abstraction.projectCurrent(eq(old, n(255)), Map.of(x, add(old, 1), y, n(7)));
    equivalent(result.formula(), bmgrv.and(eq(x, n(0)), eq(y, n(7))));
  }

  @Test
  public void booleanAbstractionRetainsDisjunctionCartesianCannot() throws Exception {
    var x = v("x");
    var y = v("y");
    var p = eq(x, n(0));
    var q = eq(y, n(1));
    var input = bmgrv.or(p, q);
    var current = Map.of(x, x, y, y);
    equivalent(
        abstraction.abstractFormula(input, current, List.of(p, q), Mode.CARTESIAN),
        bmgrv.makeTrue());
    equivalent(abstraction.abstractFormula(input, current, List.of(p, q), Mode.BOOLEAN), input);
  }

  @Test
  public void predicateAbstractionQueriesOriginalHiddenConstraints() throws Exception {
    var x = imgrv.makeVariable("x");
    var h = imgrv.makeVariable("hidden");
    var input = bmgrv.and(imgrv.greaterOrEquals(x, h), imgrv.greaterThan(h, imgrv.makeNumber(0)));
    var predicate = imgrv.greaterThan(x, imgrv.makeNumber(0));
    equivalent(abstraction.projectCurrent(input, Map.of(x, x)).formula(), bmgrv.makeTrue());
    for (var mode : List.of(Mode.CARTESIAN, Mode.BOOLEAN)) {
      equivalent(
          abstraction.abstractFormula(input, Map.of(x, x), List.of(predicate), mode), predicate);
    }
  }

  @Test
  public void negativePredicateIsRetained() throws Exception {
    var x = v("x");
    var p = eq(x, n(0));
    for (var mode : List.of(Mode.CARTESIAN, Mode.BOOLEAN)) {
      equivalent(
          abstraction.abstractFormula(eq(x, n(1)), Map.of(x, x), List.of(p), mode), bmgrv.not(p));
    }
  }

  @Test
  public void emptyPrecisionPreservesBottomAndForgetsSatisfiableValues() throws Exception {
    var x = v("x");
    for (var mode : List.of(Mode.CARTESIAN, Mode.BOOLEAN)) {
      equivalent(
          abstraction.abstractFormula(eq(x, n(1)), Map.of(x, x), Set.of(), mode), bmgrv.makeTrue());
      equivalent(
          abstraction.abstractFormula(
              bmgrv.and(eq(x, n(0)), eq(x, n(1))), Map.of(x, x), Set.of(), mode),
          bmgrv.makeFalse());
    }
  }

  @Test
  public void interfaceAndPredicateValidation() {
    var x = v("x");
    assertThrows(
        IllegalArgumentException.class,
        () ->
            abstraction.abstractFormula(
                bmgrv.makeTrue(), Map.of(x, x), List.of(eq(v("hidden"), n(0))), Mode.BOOLEAN));
    assertThrows(
        IllegalArgumentException.class,
        () -> abstraction.projectCurrent(bmgrv.makeTrue(), Map.of(x, imgrv.makeNumber(0))));
    assertThrows(
        IllegalArgumentException.class,
        () -> abstraction.projectCurrent(bmgrv.makeTrue(), Map.of(add(x, 1), x)));
  }

  @Test
  public void cacheUsesInterfaceAndPrecision() throws Exception {
    var x = v("x");
    var input = eq(x, n(0));
    var current = Map.of(x, x);
    var first = abstraction.abstractFormula(input, current, List.of(input), Mode.BOOLEAN);
    equivalent(first, abstraction.abstractFormula(input, current, List.of(input), Mode.BOOLEAN));
    assertThat(abstraction.cacheHits()).isEqualTo(1);
    equivalent(
        abstraction.abstractFormula(input, current, List.of(), Mode.BOOLEAN), bmgrv.makeTrue());
  }

  @Test
  public void nonemptyBooleanPrecisionPreservesBottomWithoutSeparateSatQuery() throws Exception {
    var x = v("x");
    var p = eq(x, n(0));
    var input = bmgrv.and(p, eq(x, n(1)));
    equivalent(
        abstraction.abstractFormula(input, Map.of(x, x), List.of(p), Mode.BOOLEAN),
        bmgrv.makeFalse());
  }
}

// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.util.predicates.abstraction;

import static com.google.common.truth.Truth.assertThat;

import java.util.List;
import java.util.Map;
import java.util.Set;
import org.junit.Before;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.cpachecker.util.predicates.bdd.BDDManagerFactory;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BooleanFormula;

/** Equivalence of the optional shortcut with ordinary Boolean abstraction, in SMT semantics. */
public class FormulaAbstractionReuseTest extends SolverViewBasedTest0 {
  private FormulaAbstraction reference;
  private FormulaAbstraction optimized;

  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  @Before
  public void init() throws Exception {
    reference =
        new FormulaAbstraction(
            solver,
            new BDDManagerFactory(config, logger).createRegionManager(),
            ShutdownNotifier.createDummy());
    optimized =
        new FormulaAbstraction(
            solver,
            new BDDManagerFactory(config, logger).createRegionManager(),
            ShutdownNotifier.createDummy(),
            true);
  }

  private void equivalent(BooleanFormula a, BooleanFormula b) throws Exception {
    assertThat(solver.isUnsat(bmgrv.xor(a, b))).isTrue();
  }

  @Test
  public void theoryInconsistentSelectedAtomsAreCanonicalBottom() throws Exception {
    var x = imgrv.makeVariable("x");
    var y = imgrv.makeVariable("y");
    var z = imgrv.makeVariable("z");
    var atoms = List.of(imgrv.lessThan(x, y), imgrv.lessThan(y, z), imgrv.lessThan(z, x));
    var result =
        optimized.abstractFormula(
            bmgrv.and(atoms), Map.of(x, x, y, y, z, z), atoms, FormulaAbstraction.Mode.BOOLEAN);
    assertThat(optimized.isFalse(result)).isTrue();
    assertThat(optimized.representableInputs()).isEqualTo(1);
    assertThat(optimized.allSatCalls()).isEqualTo(0);
  }

  @Test
  public void trueInputDoesNotEnumerateDependentPredicateValuations() throws Exception {
    var bv = mgrv.getBitvectorFormulaManager();
    var x = bv.makeVariable(4, "x");
    var predicates =
        List.of(bv.equal(x, bv.makeBitvector(4, 0)), bv.equal(x, bv.makeBitvector(4, 1)));
    var input = bmgrv.makeTrue();
    var a =
        optimized.abstractFormula(input, Map.of(x, x), predicates, FormulaAbstraction.Mode.BOOLEAN);
    var b =
        reference.abstractFormula(input, Map.of(x, x), predicates, FormulaAbstraction.Mode.BOOLEAN);
    equivalent(a, b);
    assertThat(bmgrv.isTrue(a)).isTrue();
    assertThat(optimized.allSatCalls()).isEqualTo(0);
    assertThat(reference.allSatModels()).isGreaterThan(0);
  }

  @Test
  public void reusesRenamedDisjunctionWithoutRetainingInputVariables() throws Exception {
    var x = imgrv.makeVariable("canonical.x");
    var y = imgrv.makeVariable("canonical.y");
    var oldX = imgrv.makeVariable("old.x");
    var oldY = imgrv.makeVariable("old.y");
    var p = imgrv.equal(x, imgrv.makeNumber(0));
    var q = imgrv.equal(y, imgrv.makeNumber(1));
    var input =
        bmgrv.or(imgrv.equal(oldX, imgrv.makeNumber(0)), imgrv.equal(oldY, imgrv.makeNumber(1)));
    var current = Map.of(x, oldX, y, oldY);
    var a =
        optimized.abstractFormula(input, current, List.of(p, q), FormulaAbstraction.Mode.BOOLEAN);
    equivalent(
        a,
        reference.abstractFormula(input, current, List.of(p, q), FormulaAbstraction.Mode.BOOLEAN));
    equivalent(a, bmgrv.or(p, q));
    assertThat(mgrv.extractVariableNames(a)).containsExactly("canonical.x", "canonical.y");
    assertThat(optimized.representableInputs()).isEqualTo(1);
  }

  @Test
  public void hiddenConstraintsAndUnselectedAtomsStillUseSolver() throws Exception {
    var x = imgrv.makeVariable("x");
    var h = imgrv.makeVariable("hidden");
    var p = imgrv.greaterThan(x, imgrv.makeNumber(0));
    var current = Map.of(x, x);
    var inputs =
        List.of(
            bmgrv.and(imgrv.greaterThan(x, h), imgrv.greaterThan(h, imgrv.makeNumber(0))),
            bmgrv.and(imgrv.greaterThan(x, h), imgrv.greaterThan(h, x)),
            imgrv.equal(x, imgrv.makeNumber(7)));
    for (var input : inputs) {
      equivalent(
          optimized.abstractFormula(input, current, List.of(p), FormulaAbstraction.Mode.BOOLEAN),
          reference.abstractFormula(input, current, List.of(p), FormulaAbstraction.Mode.BOOLEAN));
    }
    assertThat(optimized.representableInputs()).isAtMost(1);
    assertThat(optimized.allSatCalls()).isAtLeast(2);
  }

  @Test
  public void booleanCombinationsAndVocabulariesMatchReference() throws Exception {
    var x = imgrv.makeVariable("x");
    var y = imgrv.makeVariable("y");
    var p = imgrv.equal(x, imgrv.makeNumber(0));
    var q = imgrv.equal(y, imgrv.makeNumber(1));
    var relation = imgrv.equal(x, y);
    var inputs =
        List.of(
            bmgrv.makeFalse(),
            bmgrv.and(p, q),
            bmgrv.or(p, q),
            bmgrv.xor(p, q),
            bmgrv.not(p),
            bmgrv.equivalence(p, q),
            bmgrv.and(bmgrv.or(p, q), relation));
    for (var predicates :
        List.of(
            Set.<BooleanFormula>of(), Set.of(p), Set.of(bmgrv.not(p), q), Set.of(p, q, relation))) {
      for (var input : inputs) {
        equivalent(
            optimized.abstractFormula(
                input, Map.of(x, x, y, y), predicates, FormulaAbstraction.Mode.BOOLEAN),
            reference.abstractFormula(
                input, Map.of(x, x, y, y), predicates, FormulaAbstraction.Mode.BOOLEAN));
      }
    }
    // A representable disjunction is NOT a Cartesian conjunction; the shortcut must stay disabled.
    equivalent(
        optimized.abstractFormula(
            bmgrv.or(p, q), Map.of(x, x, y, y), List.of(p, q), FormulaAbstraction.Mode.CARTESIAN),
        bmgrv.makeTrue());
  }
}

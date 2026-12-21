// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.util.predicates.abstraction;

import static com.google.common.truth.Truth.assertThat;

import java.util.List;
import java.util.Map;
import java.util.Set;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.cpachecker.util.predicates.bdd.BDDManagerFactory;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.BooleanFormula;

public class FormulaPredicateSelectionTest extends SolverViewBasedTest0 {
  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  private FormulaAbstraction abstraction(boolean filter) throws Exception {
    var configuration =
        Configuration.builder()
            .copyFrom(config)
            .setOption(
                "cpa.formulaAbstraction.filterIrrelevantPredicates", Boolean.toString(filter))
            .build();
    return new FormulaAbstraction(
        solver,
        new BDDManagerFactory(config, logger).createRegionManager(),
        ShutdownNotifier.createDummy(),
        configuration);
  }

  @Test
  public void selectionUsesInstantiatedInputNamesAndRetainsConstants() {
    var x = imgrv.makeVariable("canonical.x");
    var old = imgrv.makeVariable("old.x");
    var y = imgrv.makeVariable("y");
    var p = imgrv.equal(x, imgrv.makeNumber(0));
    var q = imgrv.equal(y, imgrv.makeNumber(0));
    assertThat(
            FormulaPredicateSelection.relevantToInput(
                mgrv,
                imgrv.equal(old, imgrv.makeNumber(1)),
                Map.of(x, old),
                List.of(p, q, bmgrv.makeFalse())))
        .containsExactly(p, bmgrv.makeFalse());
  }

  @Test
  public void relevanceCanWeakenBooleanRelationsButCannotStrengthen() throws Exception {
    var x = imgrv.makeVariable("x");
    var y = imgrv.makeVariable("y");
    var input = imgrv.equal(x, imgrv.makeNumber(0));
    var p = imgrv.equal(x, y);
    var q = imgrv.equal(y, imgrv.makeNumber(0));
    var current = Map.of(x, x, y, y);
    var exact =
        abstraction(false)
            .abstractFormula(input, current, List.of(p, q), FormulaAbstraction.Mode.BOOLEAN);
    var filtered =
        abstraction(true)
            .abstractFormula(input, current, List.of(p, q), FormulaAbstraction.Mode.BOOLEAN);
    assertThat(solver.isUnsat(bmgrv.and(exact, bmgrv.not(filtered)))).isTrue();
    assertThat(solver.isUnsat(bmgrv.and(filtered, bmgrv.not(exact)))).isFalse();
    assertThat(solver.isUnsat(bmgrv.xor(filtered, bmgrv.makeTrue()))).isTrue();
  }

  @Test
  public void emptySelectedPrecisionStillDetectsHiddenContradiction() throws Exception {
    var x = imgrv.makeVariable("x");
    var h = imgrv.makeVariable("hidden");
    var k = imgrv.makeVariable("hidden2");
    var input = bmgrv.and(imgrv.greaterThan(h, k), imgrv.greaterThan(k, h));
    var result =
        abstraction(true)
            .abstractFormula(
                input,
                Map.of(x, x),
                Set.of(imgrv.equal(x, imgrv.makeNumber(0))),
                FormulaAbstraction.Mode.BOOLEAN);
    assertThat(bmgrv.isFalse(result)).isTrue();
  }

  @Test
  public void zeroInputAvoidsEnumeratingFreePredicateCombinations() throws Exception {
    var engine = abstraction(true);
    var x = imgrv.makeVariable("x");
    var y = imgrv.makeVariable("y");
    BooleanFormula result =
        engine.abstractFormula(
            bmgrv.makeTrue(),
            Map.of(x, x, y, y),
            List.of(imgrv.equal(x, imgrv.makeNumber(0)), imgrv.equal(y, imgrv.makeNumber(0))),
            FormulaAbstraction.Mode.BOOLEAN);
    assertThat(bmgrv.isTrue(result)).isTrue();
    assertThat(engine.irrelevantPredicates()).isEqualTo(2);
    assertThat(engine.allSatCalls()).isEqualTo(0);
  }
}

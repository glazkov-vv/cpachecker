// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import static com.google.common.truth.Truth.assertThat;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Base64;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.junit.After;
import org.junit.Before;
import org.junit.Test;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.cfa.types.c.CNumericTypes;
import org.sosy_lab.cpachecker.util.predicates.smt.SolverViewBasedTest0;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;

public class SymbolicPredicatePrecisionTest extends SolverViewBasedTest0 {
  private String oldScope;
  private String oldPrecision;
  private String oldPropagation;
  private Path file;

  @Override
  protected Solvers solverToUse() {
    return Solvers.MATHSAT5;
  }

  @Before
  public void saveProperties() throws Exception {
    oldPropagation = System.getProperty("symbolic.predicatePropagation");
    System.clearProperty("symbolic.predicatePropagation");
    oldScope = System.getProperty("symbolic.predicateScope");
    oldPrecision = System.getProperty("symbolic.precision");
    System.clearProperty("symbolic.precision");
    file = Files.createTempFile("scoped-predicates-", ".precision");
  }

  @After
  public void restoreProperties() throws Exception {
    restore("symbolic.predicateScope", oldScope);
    restore("symbolic.predicatePropagation", oldPropagation);
    restore("symbolic.precision", oldPrecision);
    Files.deleteIfExists(file);
  }

  private void restore(String key, String value) {
    if (value == null) {
      System.clearProperty(key);
    } else {
      System.setProperty(key, value);
    }
  }

  private SymbolicPredicatePrecision precision() throws Exception {
    return new SymbolicPredicatePrecision(config, mgrv, List.of());
  }

  private SymbolicPredicateDomain domain() throws Exception {
    return new SymbolicPredicateDomain(
        solver,
        config,
        logger,
        ShutdownNotifier.createDummy(),
        MachineModel.LINUX32,
        Optional.empty(),
        List.of());
  }

  private SymbolicThreadState state(CFANode node) {
    var bv = mgrv.getBitvectorFormulaManager();
    return new SymbolicThreadState(
        "A",
        node,
        1,
        Map.of(
            "main::x", new SymbolicThreadState.Value(bv.makeBitvector(32, 7), CNumericTypes.INT)),
        List.of(),
        Map.of(),
        Set.of(),
        List.of(),
        Set.of(),
        "",
        SymbolicHistory.empty(),
        null,
        false,
        false);
  }

  @Test
  public void learnedLocationPrecisionSurvivesRestartWithoutBecomingGlobal() throws Exception {
    System.setProperty("symbolic.predicateScope", "location");
    var node = CFANode.newDummyCFANode("main");
    var elsewhere = CFANode.newDummyCFANode("main");
    var projected = domain().project(state(node));
    assertThat(projected.history().data()).isEmpty();
    var recovery = SymbolicPathTrace.recover(projected.history().trace());
    assertThat(recovery.history()).isNotNull();
    var p = precision();
    assertThat(p.refine(recovery.candidates(), file)).isGreaterThan(0);
    assertThat(p.size()).isEqualTo(0); // Active precision is not mutated by a restart request.
    System.setProperty("symbolic.precision", file.toString());
    var refined = domain();
    var retained = refined.project(state(node));
    var x = retained.locals().get("main::x").formula();
    var seven = mgrv.getBitvectorFormulaManager().makeBitvector(32, 7);
    assertThat(
            solver.isUnsat(
                bmgrv.xor(bmgrv.and(retained.history().data()), mgrv.makeEqual(x, seven))))
        .isTrue();
    assertThat(refined.project(state(elsewhere)).history().data()).isEmpty();
    var restored = precision();
    assertThat(restored.refine(recovery.candidates(), file)).isEqualTo(0);
  }

  @Test
  public void functionScopeSharesCutsButSeparatesFunctions() throws Exception {
    System.setProperty("symbolic.predicateScope", "function");
    var first = CFANode.newDummyCFANode("main");
    var second = CFANode.newDummyCFANode("main");
    var other = CFANode.newDummyCFANode("worker");
    var p = precision();
    assertThat(p.context(first)).isEqualTo(p.context(second));
    assertThat(p.context(first)).isNotEqualTo(p.context(other));
  }

  @Test
  public void globalPrecisionFileRemainsUsableInLocationMode() throws Exception {
    System.setProperty("symbolic.predicateScope", "location");
    var predicate =
        mgrv.makeEqual(
            mgrv.getBitvectorFormulaManager().makeVariable(32, "v"),
            mgrv.getBitvectorFormulaManager().makeBitvector(32, 1));
    var encoded =
        Base64.getUrlEncoder()
            .withoutPadding()
            .encodeToString(
                mgrv.dumpFormula(predicate)
                    .toString()
                    .getBytes(java.nio.charset.StandardCharsets.UTF_8));
    Files.writeString(file, "predicate " + encoded + "\n");
    System.setProperty("symbolic.precision", file.toString());
    assertThat(precision().snapshot().at("arbitrary").predicates()).containsExactly(predicate);
  }

  @Test(expected = InvalidConfigurationException.class)
  public void rejectsUnknownScope() throws Exception {
    System.setProperty("symbolic.predicateScope", "typo");
    precision();
  }

  @Test(expected = org.sosy_lab.cpachecker.exceptions.CPAException.class)
  public void rejectsMismatchedCompanionLocation() throws Exception {
    System.setProperty("symbolic.predicateScope", "location");
    var d = domain();
    var local = state(CFANode.newDummyCFANode("main"));
    var other = state(CFANode.newDummyCFANode("main"));
    d.precisionAdjustment(
            org.sosy_lab.cpachecker.core.defaults.StaticPrecisionAdjustment.getInstance())
        .prec(local, d.initialPrecision(), null, s -> s, other);
  }

  @Test
  public void causalPolicyCarriesPredicatesAcrossCompatibleCutsOnly() throws Exception {
    System.setProperty("symbolic.predicateScope", "location");
    System.setProperty("symbolic.predicatePropagation", "causal");
    var start = CFANode.newDummyCFANode("main");
    var later = CFANode.newDummyCFANode("main");
    var absent = CFANode.newDummyCFANode("main");
    var p = precision();
    var bv = mgrv.getBitvectorFormulaManager();
    var x = bv.makeVariable(32, "interface.x");
    var y = bv.makeVariable(32, "interface.y");
    var predicate = mgrv.makeEqual(x, bv.makeBitvector(32, 7));
    var encoded =
        Base64.getUrlEncoder()
            .withoutPadding()
            .encodeToString(
                mgrv.dumpFormula(predicate)
                    .toString()
                    .getBytes(java.nio.charset.StandardCharsets.UTF_8));
    Set<String> metadata = new java.util.LinkedHashSet<>();
    metadata.addAll(p.locate(Set.of(encoded), start, List.of(x)));
    metadata.addAll(p.locate(Set.of(), later, List.of(x)));
    metadata.addAll(p.locate(Set.of(), absent, List.of(y)));
    assertThat(p.refine(metadata, file)).isEqualTo(2);
    System.setProperty("symbolic.precision", file.toString());
    var refined = precision();
    assertThat(refined.snapshot().at(p.context(start)).predicates()).containsExactly(predicate);
    assertThat(refined.snapshot().at(p.context(later)).predicates()).containsExactly(predicate);
    assertThat(refined.snapshot().at(p.context(absent)).predicates()).isEmpty();
    assertThat(refined.snapshot().at("unvisited").predicates()).isEmpty();
    assertThat(refined.refine(metadata, file)).isEqualTo(0);
  }

  @Test
  public void cartesianPolicyIsSelectedThroughCpaConfiguration() throws Exception {
    var configured =
        org.sosy_lab.common.configuration.Configuration.builder()
            .copyFrom(config)
            .setOption("cpa.symbolicThread.predicates.abstraction", "CARTESIAN")
            .build();
    var p = new SymbolicPredicatePrecision(configured, mgrv, List.of());
    assertThat(p.snapshot().at("any").mode())
        .isEqualTo(
            org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction.Mode.CARTESIAN);
  }

  @Test(expected = InvalidConfigurationException.class)
  public void rejectsLossyProjectionAsPredicateMode() throws Exception {
    var configured =
        org.sosy_lab.common.configuration.Configuration.builder()
            .copyFrom(config)
            .setOption("cpa.symbolicThread.predicates.abstraction", "PROJECT")
            .build();
    new SymbolicPredicatePrecision(configured, mgrv, List.of());
  }
}

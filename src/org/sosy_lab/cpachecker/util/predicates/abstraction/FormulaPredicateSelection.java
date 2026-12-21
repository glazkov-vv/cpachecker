// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.util.predicates.abstraction;

import java.util.Collection;
import java.util.Collections;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;

/** PredicateCPA-style input relevance, independent of program encoding and state layout. */
public final class FormulaPredicateSelection {
  private FormulaPredicateSelection() {}

  /**
   * Retain predicates sharing a variable with the input, plus variable-free predicates (which may
   * contain UFs). This is a precision weakening, not an equivalence-preserving rewrite: two
   * predicates may jointly convey a relation even when one has no input variables.
   */
  public static Set<BooleanFormula> relevantToInput(
      FormulaManagerView fmgr,
      BooleanFormula input,
      Map<Formula, Formula> names,
      Collection<BooleanFormula> predicates) {
    Set<String> variables = fmgr.extractVariableNames(input);
    Set<BooleanFormula> result = new LinkedHashSet<>();
    for (var predicate : predicates) {
      Set<String> used = fmgr.extractVariableNames(fmgr.substitute(predicate, names));
      if (used.isEmpty() || !Collections.disjoint(used, variables)) {
        result.add(predicate);
      }
    }
    return result;
  }
}

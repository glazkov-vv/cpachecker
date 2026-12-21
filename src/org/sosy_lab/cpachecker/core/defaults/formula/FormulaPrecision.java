// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.core.defaults.formula;

import java.util.Collection;
import java.util.LinkedHashSet;
import java.util.Set;
import org.sosy_lab.cpachecker.core.interfaces.Precision;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction.Mode;
import org.sosy_lab.java_smt.api.BooleanFormula;

/** Immutable formula precision; refinement policy belongs to the owning CPA. */
public record FormulaPrecision(Mode mode, Set<BooleanFormula> predicates) implements Precision {
  public FormulaPrecision {
    predicates = Set.copyOf(predicates);
  }

  public FormulaPrecision addPredicates(Collection<BooleanFormula> additional) {
    var expanded = new LinkedHashSet<>(predicates);
    expanded.addAll(additional);
    return expanded.equals(predicates) ? this : new FormulaPrecision(mode, expanded);
  }
}

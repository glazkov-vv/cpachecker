// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.core.defaults.formula;

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Set;
import org.sosy_lab.cpachecker.core.interfaces.Precision;
import org.sosy_lab.java_smt.api.BooleanFormula;

/** Immutable, encoder-independent predicates indexed by a host CPA's control context. */
public record ScopedFormulaPrecision(
    FormulaPrecision global, Map<String, Set<BooleanFormula>> scopes) implements Precision {
  public ScopedFormulaPrecision {
    Map<String, Set<BooleanFormula>> copy = new LinkedHashMap<>();
    scopes.forEach((key, predicates) -> copy.put(key, Set.copyOf(predicates)));
    scopes = Map.copyOf(copy);
  }

  public FormulaPrecision at(String context) {
    return global.addPredicates(scopes.getOrDefault(context, Set.of()));
  }
}

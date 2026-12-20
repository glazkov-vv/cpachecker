// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.Set;
import org.sosy_lab.cpachecker.core.defaults.formula.ScopedFormulaPrecision;
import org.sosy_lab.cpachecker.core.interfaces.Precision;

/** Immutable site and value precision shared by all threads in one CEGAR iteration. */
record SymbolicThreadPrecision(
    Set<Integer> sites,
    ScopedFormulaPrecision predicates,
    Set<SymbolicConstraintPrecision.Rule> constraints,
    Set<SymbolicWriteCatalogue.Key> catalogue)
    implements Precision {
  SymbolicThreadPrecision {
    sites = Set.copyOf(sites);
    constraints = Set.copyOf(constraints);
    catalogue = Set.copyOf(catalogue);
  }
}

// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.LinkedHashSet;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BitvectorFormula;

/** A pass may resolve a read only if every possible source and intervening write was retained. */
@Options(prefix = "cpa.symbolicThread")
final class SymbolicWriteCatalogue {
  enum Mode {
    FULL,
    REGION,
    CELL
  }

  @Option(
      secure = true,
      description = "Activate write sources on deferred reads in rejected traces")
  private Mode writeCatalogue = Mode.FULL;

  // A null address requests the whole region. A mutex key already names a single object.
  record Key(String region, @Nullable BitvectorFormula address) {}

  private final FormulaManagerView fmgr;
  private Set<Key> active = Set.of();
  private final Set<Key> staged = new LinkedHashSet<>();
  private long retained, omitted, deferred;

  SymbolicWriteCatalogue(FormulaManagerView pFmgr, Configuration config)
      throws InvalidConfigurationException {
    fmgr = pFmgr;
    config.inject(this);
  }

  boolean incremental() {
    return writeCatalogue != Mode.FULL;
  }

  Set<Key> snapshot() {
    return active;
  }

  private boolean covers(Key key) {
    return active.contains(key) || active.contains(new Key(key.region(), null));
  }

  // This is computed for each read, including a different alias on an already refined CFA edge.
  @Nullable Key missing(SymbolicHistory.Access read) {
    if (!incremental()) {
      return null;
    }
    var address = read.address();
    if (writeCatalogue == Mode.REGION
        || (address != null && !fmgr.extractVariableNames(address).isEmpty())) {
      address = null;
    }
    var key = new Key(read.location(), address);
    if (covers(key)) {
      return null;
    }
    deferred++;
    return key;
  }

  boolean retain(String region, @Nullable BitvectorFormula address) {
    if (!incremental()) {
      return true;
    }
    for (var key : active) {
      if (key.region().equals(region)
          && (key.address() == null
              || address == null
              || !fmgr.getBooleanFormulaManager()
                  .isFalse(fmgr.makeEqual(address, key.address())))) {
        // Only a syntactically false equality excludes a write in an active region.
        retained++;
        return true;
      }
    }
    omitted++;
    return false;
  }

  int request(Set<Key> keys) {
    for (var key : keys) {
      if (!covers(key)) {
        staged.add(key);
      }
    }
    return staged.size();
  }

  void install() {
    if (!staged.isEmpty()) {
      staged.addAll(active);
      active = Set.copyOf(staged);
      staged.clear();
    }
  }

  String passStatistics() {
    return incremental() ? " catalogue_keys=" + active.size() + " new_keys=" + staged.size() : "";
  }

  void printStatistics(PrintStream out) {
    if (incremental()) {
      out.println("Write catalogue policy:          " + writeCatalogue);
      out.println("Writes retained in catalogue:    " + retained);
      out.println("Writes kept only for replay:     " + omitted);
      out.println("Reads without active catalogue:  " + deferred);
    }
  }
}

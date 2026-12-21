// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.LinkedHashMap;
import java.util.function.IntSupplier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;

/**
 * Source-catalogue TOP for the initial, source-free precision. Its contract requires the read
 * adapter: every ordinary read consumes TOP until error refinement requests a concrete site. Once
 * any site is requested, retain the original catalogue conservatively. Mutex writes can be omitted
 * only while all mutex reads also use TOP. Unpublished writes are never removed. Exact write
 * fragments remain in replay provenance.
 */
@Options(prefix = "cpa.symbolicThread")
final class SymbolicSourceAbstraction {
  @Option(
      secure = true,
      description =
          "Omit unobservable ordinary write sources and projections at empty site precision")
  private boolean abstractUnobservedSources = false;

  private final IntSupplier trackedSites;
  private final boolean deferMutex;
  private long forgottenWrites, suppressedPublications;

  SymbolicSourceAbstraction(Configuration config, SymbolicCoarsePrecision coarse)
      throws InvalidConfigurationException {
    trackedSites = SymbolicPathPrecision::size;
    deferMutex = coarse.frontier();
    config.inject(this);
  }

  @SuppressWarnings("options") // Tests supply the source policy directly.
  SymbolicSourceAbstraction(boolean enabled, IntSupplier sites) {
    abstractUnobservedSources = enabled;
    trackedSites = sites;
    deferMutex = false;
  }

  boolean retain(SymbolicThreadState state, SymbolicHistory.Access write) {
    return !abstractUnobservedSources
        || trackedSites.getAsInt() > 0
        || (!deferMutex && write.location().startsWith("mutex:"))
        || state.pendingWrites().contains(write.event());
  }

  SymbolicHistory project(SymbolicThreadState state) {
    var history = state.history();
    if (!abstractUnobservedSources || trackedSites.getAsInt() > 0) {
      return history;
    }
    var writes = new LinkedHashMap<String, SymbolicHistory.Access>();
    history
        .writes()
        .forEach(
            (event, write) -> {
              if (retain(state, write)) {
                writes.put(event, write);
              }
            });
    // A concrete retained read must always keep all of its source records.
    for (var read : history.reads().values()) {
      for (String source : read.sources()) {
        var write = history.writes().get(source);
        if (write != null) {
          writes.put(source, write);
        }
      }
    }
    forgottenWrites += history.writes().size() - writes.size();
    return history.withProjectedWrites(writes);
  }

  boolean retainPublication(
      SymbolicThreadModularState.Publication publication,
      SymbolicThreadState original,
      SymbolicThreadState projected) {
    boolean keep =
        !original.history().writes().containsKey(publication.effect().event())
            || projected.history().writes().containsKey(publication.effect().event());
    if (!keep) {
      suppressedPublications++;
    }
    return keep;
  }

  void printStatistics(PrintStream out) {
    out.println("Unobserved write sources omitted: " + forgottenWrites);
    out.println("Unobserved publications omitted:  " + suppressedPublications);
  }
}

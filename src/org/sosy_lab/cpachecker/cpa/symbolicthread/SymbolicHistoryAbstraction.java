// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Set;
import java.util.function.Predicate;

/**
 * Precision-directed weakening of the operational history, before ordinary state coverage. Exact
 * causal provenance is unchanged. This is not a history-blind equality comparator.
 */
final class SymbolicHistoryAbstraction {
  enum Mode {
    NONE,
    PRECISION,
    FRONTIER
  }

  private final Mode mode;
  private final Predicate<String> tracked;
  private long projections, eventsDropped, readsDropped, ordersDropped;

  static Mode configuredMode() {
    return switch (System.getProperty("symbolic.historyAbstraction", "none")) {
      case "none" -> Mode.NONE;
      case "precision" -> Mode.PRECISION;
      default ->
          throw new IllegalArgumentException(
              "symbolic.historyAbstraction must be none or precision");
    };
  }

  SymbolicHistoryAbstraction(Mode pMode, Predicate<String> pTracked) {
    mode = pMode;
    tracked = pTracked;
  }

  boolean enabled() {
    return mode != Mode.NONE;
  }

  SymbolicHistory project(SymbolicThreadState state) {
    var history = state.history();
    if (!enabled()) {
      return history;
    }
    if (history.alternatives()) {
      throw new IllegalArgumentException("History projection requires separate alternatives");
    }
    // These records are still read by transfer/apply, not merely used as feasibility constraints.
    // Keep every available source: deleting a possible source would be an underapproximation.
    Set<String> keep = new LinkedHashSet<>(history.writes().keySet());
    keep.addAll(state.pendingWrites());
    keep.addAll(state.atomicStack());
    if (!state.last().isEmpty()) {
      keep.add(state.last());
    }
    history
        .atomicEnds()
        .forEach(
            (begin, end) -> {
              keep.add(begin);
              if (!end.isEmpty()) {
                keep.add(end);
              }
            });
    // BnB uses these records for allocation existence, repeated malloc and spawn restrictions.
    history
        .events()
        .forEach(
            (id, event) -> {
              if (event.spawn() || event.allocation() != null || tracked.test(id)) {
                keep.add(id);
              }
            });
    var reads = new LinkedHashMap<String, SymbolicHistory.Read>();
    history
        .reads()
        .forEach(
            (id, read) -> {
              if (tracked.test(id)) {
                reads.put(id, read);
                keep.add(id);
                keep.addAll(read.sources());
              }
            });
    var events = new LinkedHashMap<String, SymbolicHistory.Event>();
    history
        .events()
        .forEach(
            (id, event) -> {
              if (keep.contains(id)) {
                events.put(id, event);
              }
            });
    var orders = new LinkedHashSet<SymbolicHistory.Order>();
    for (var order : history.order()) {
      // An edge survives only when precision requests BOTH occurrences. Mandatory access/
      // synchronization records do not implicitly request all their historical ordering.
      if (tracked.test(order.before()) && tracked.test(order.after())) {
        orders.add(order);
      }
    }
    projections++;
    eventsDropped += history.events().size() - events.size();
    readsDropped += history.reads().size() - reads.size();
    ordersDropped += history.order().size() - orders.size();
    return history.withProjectedConstraints(events, reads, orders);
  }

  void printStatistics(PrintStream out) {
    out.println("History abstraction mode:         " + mode);
    out.println("History abstraction applications: " + projections);
    out.println("History events forgotten:         " + eventsDropped);
    out.println("History reads forgotten:          " + readsDropped);
    out.println("History orders forgotten:         " + ordersDropped);
  }
}

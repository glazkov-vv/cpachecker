// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.java_smt.api.BooleanFormula;

/** Derivation DAG of local symbolic trace fragments, not accumulated exact states. */
final class SymbolicPathTrace {
  private static final ThreadLocal<Boolean> RECOVERING = ThreadLocal.withInitial(() -> false);

  static boolean recovering() {
    return RECOVERING.get();
  }

  static boolean enabled() {
    return SymbolicStatePruning.enabled() && !recovering();
  }

  record Fragment(
      Map<String, SymbolicHistory.Event> events,
      Map<String, SymbolicHistory.Access> writes,
      Map<String, SymbolicHistory.Read> reads,
      Map<String, Integer> steps,
      Set<SymbolicHistory.Order> order,
      Set<BooleanFormula> data,
      Map<String, String> atomics) {
    boolean empty() {
      return events.isEmpty()
          && writes.isEmpty()
          && reads.isEmpty()
          && steps.isEmpty()
          && order.isEmpty()
          && data.isEmpty()
          && atomics.isEmpty();
    }
  }

  private record DeferredRead(String event, SymbolicWriteCatalogue.@Nullable Key demand) {}

  static sealed class Node permits Choice {
    final List<Node> parents;
    final Fragment delta;
    final java.util.function.Supplier<Set<String>> candidates;
    final java.util.function.Supplier<Set<String>> currentCandidates;
    final Set<DeferredRead> deferredReads;

    Node(List<Node> pParents, Fragment pDelta) {
      this(pParents, pDelta, Set.of());
    }

    Node(List<Node> pParents, Fragment pDelta, Set<String> pCandidates) {
      this(pParents, pDelta, () -> Set.copyOf(pCandidates));
    }

    Node(
        List<Node> pParents,
        Fragment pDelta,
        java.util.function.Supplier<Set<String>> pCandidates) {
      this(pParents, pDelta, pCandidates, Set.of());
    }

    Node(
        List<Node> pParents,
        Fragment pDelta,
        java.util.function.Supplier<Set<String>> pCandidates,
        Set<DeferredRead> pDeferredReads) {
      this(pParents, pDelta, pCandidates, Set::of, pDeferredReads);
    }

    Node(
        List<Node> pParents,
        Fragment pDelta,
        java.util.function.Supplier<Set<String>> pCandidates,
        java.util.function.Supplier<Set<String>> pCurrentCandidates,
        Set<DeferredRead> pDeferredReads) {
      parents = List.copyOf(pParents);
      delta = pDelta;
      candidates = com.google.common.base.Suppliers.memoize(pCandidates::get);
      currentCandidates = com.google.common.base.Suppliers.memoize(pCurrentCandidates::get);
      deferredReads = Set.copyOf(pDeferredReads);
    }
  }

  // Ordinary parents are conjunctive (producer and receiver). A merge is a choice instead.
  private static final class Choice extends Node {
    Choice(List<Node> alternatives) {
      super(
          alternatives,
          new Fragment(Map.of(), Map.of(), Map.of(), Map.of(), Set.of(), Set.of(), Map.of()));
    }
  }

  static Node choice(List<SymbolicHistory> histories) {
    return new Choice(
        histories.stream()
            .map(h -> java.util.Objects.requireNonNull(h.trace(), "Missing merge provenance"))
            .distinct()
            .toList());
  }

  // Enumerate only choices actually visited in this causal DAG. A shared node is visited once,
  // so two effects descending from the same join must agree on its predecessor.
  private static final class Route {
    private final List<Integer> indices = new ArrayList<>();
    private final List<Integer> sizes = new ArrayList<>();

    Node select(Choice choice) {
      int position = sizes.size();
      sizes.add(choice.parents.size());
      if (indices.size() == position) {
        indices.add(0);
      }
      return choice.parents.get(indices.get(position));
    }

    boolean advance() {
      for (int i = sizes.size() - 1; i >= 0; i--) {
        if (indices.get(i) + 1 < sizes.get(i)) {
          indices.set(i, indices.get(i) + 1);
          indices.subList(i + 1, indices.size()).clear();
          sizes.clear();
          return true;
        }
      }
      return false;
    }
  }

  record Candidate(Recovery recovery, boolean validated) {}

  static Candidate validate(@Nullable Node root, SymbolicHistorySolver solver)
      throws org.sosy_lab.java_smt.api.SolverException, InterruptedException {
    var route = new Route();
    Recovery rejected = null;
    do {
      if (Thread.interrupted()) {
        throw new InterruptedException();
      }
      var result = recover(root, true, route);
      if (result.history() != null && solver.validateRecoveredPath(result.history())) {
        return new Candidate(result, true);
      }
      // A deferred read requires another precision round. Never report a concrete bug for it.
      if (!result.deferredSites().isEmpty()) {
        return new Candidate(result, false);
      }
      if (rejected == null) {
        rejected = result;
      }
    } while (route.advance());
    return new Candidate(rejected, false);
  }

  record Recovery(
      @Nullable SymbolicHistory history,
      Set<Integer> sites,
      int fragments,
      @Nullable String conflict,
      java.util.function.Supplier<Set<String>> candidateSupplier,
      java.util.function.Supplier<Set<String>> currentCandidateSupplier,
      Set<Integer> deferredSites,
      Set<SymbolicWriteCatalogue.Key> demands) {
    Set<String> candidates() {
      return candidateSupplier.get();
    }

    Set<String> currentCandidates() {
      return currentCandidateSupplier.get();
    }
  }

  static SymbolicHistory deferRead(
      SymbolicHistory history, String event, SymbolicWriteCatalogue.@Nullable Key demand) {
    if (!enabled()) {
      throw new IllegalStateException("Abstract reads require replay provenance");
    }
    var empty = new Fragment(Map.of(), Map.of(), Map.of(), Map.of(), Set.of(), Set.of(), Map.of());
    return history.withTrace(
        new Node(
            history.trace() == null ? List.of() : List.of(history.trace()),
            empty,
            Set::of,
            Set.of(new DeferredRead(event, demand))));
  }

  static SymbolicHistory annotate(SymbolicHistory history, Set<String> candidates) {
    if (candidates.isEmpty()) {
      return history;
    }
    return annotate(history, () -> candidates);
  }

  static SymbolicHistory annotate(
      SymbolicHistory history, java.util.function.Supplier<Set<String>> candidates) {
    return annotate(history, candidates, Set::of);
  }

  static SymbolicHistory annotate(
      SymbolicHistory history,
      java.util.function.Supplier<Set<String>> candidates,
      java.util.function.Supplier<Set<String>> currentCandidates) {
    var empty = new Fragment(Map.of(), Map.of(), Map.of(), Map.of(), Set.of(), Set.of(), Map.of());
    return history.withTrace(
        new Node(
            history.trace() == null ? List.of() : List.of(history.trace()),
            empty,
            candidates,
            currentCandidates,
            Set.of()));
  }

  private static <T> Map<String, T> difference(
      Map<String, T> current,
      List<SymbolicHistory> inputs,
      java.util.function.Function<SymbolicHistory, Map<String, T>> field) {
    if (current.isEmpty()) {
      return Map.of();
    }
    if (current instanceof SymbolicHistory.SnapshotMap<?, ?> snapshot) {
      for (var input : inputs) {
        if (snapshot.snapshot() == field.apply(input)) {
          return Map.of();
        }
      }
    }
    Map<String, T> result = new LinkedHashMap<>();
    current.forEach(
        (key, value) -> {
          if (inputs.stream().noneMatch(h -> value.equals(field.apply(h).get(key)))) {
            result.put(key, value);
          }
        });
    return Map.copyOf(result);
  }

  static @Nullable Node capture(
      SymbolicHistory.Builder b,
      List<SymbolicHistory> inputs,
      Map<String, SymbolicHistory.Event> originalEvents) {
    if (!enabled()) {
      return null;
    }
    List<Node> parents = new ArrayList<>();
    Set<Node> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    for (var input : inputs) {
      if (input.trace() != null && seen.add(input.trace())) {
        parents.add(input.trace());
      }
    }
    var events = new LinkedHashMap<>(difference(b.events, inputs, SymbolicHistory::events));
    // Keep the original CFA description even if the abstract state canonicalizes it.
    events.putAll(originalEvents);
    Set<SymbolicHistory.Order> order = new LinkedHashSet<>(b.order);
    Set<BooleanFormula> data = new LinkedHashSet<>(b.data);
    inputs.forEach(
        h -> {
          order.removeAll(h.order());
          data.removeAll(h.data());
        });
    var fragment =
        new Fragment(
            Map.copyOf(events),
            difference(b.writes, inputs, SymbolicHistory::writes),
            difference(b.reads, inputs, SymbolicHistory::reads),
            difference(b.steps, inputs, SymbolicHistory::steps),
            Set.copyOf(order),
            Set.copyOf(data),
            difference(b.atomicEnds, inputs, SymbolicHistory::atomicEnds));
    if (fragment.empty() && parents.size() <= 1) {
      return parents.isEmpty() ? null : parents.get(0);
    }
    return new Node(parents, fragment);
  }

  /** Called only for a candidate error; traverses its local/effect causal derivation. */
  static Recovery recover(@Nullable Node root) {
    return recover(root, true, new Route());
  }

  /**
   * Reconstruct a cut on the current error's ancestry without recursively harvesting candidates.
   */
  static Recovery recoverForRefinement(@Nullable Node root) {
    if (!recovering()) {
      throw new IllegalStateException("Current-value replay outside error path");
    }
    return recover(root, false, new Route());
  }

  private static Recovery recover(@Nullable Node root, boolean harvestCandidates, Route route) {
    boolean wasRecovering = recovering();
    RECOVERING.set(true);
    try {
      var exact = new SymbolicHistory.Builder();
      Set<Integer> sites = new LinkedHashSet<>();
      List<Node> candidateNodes = new ArrayList<>();
      Set<DeferredRead> deferred = new LinkedHashSet<>();
      Map<String, Set<Integer>> occurrenceSites = new LinkedHashMap<>();
      Set<Node> seen = Collections.newSetFromMap(new IdentityHashMap<>());
      var todo = new java.util.ArrayDeque<Node>();
      if (root != null) {
        todo.add(root);
      }
      String conflict = null;
      while (!todo.isEmpty()) {
        Node node = todo.removeFirst();
        if (!seen.add(node)) {
          continue;
        }
        sites.addAll(node.delta.steps().values());
        node.delta
            .steps()
            .forEach(
                (step, site) ->
                    occurrenceSites
                        .computeIfAbsent(step, unused -> new LinkedHashSet<>())
                        .add(site));
        deferred.addAll(node.deferredReads);
        if (harvestCandidates) {
          candidateNodes.add(node);
        }
        // Continue traversing after a conflict to collect the complete causal
        // trace's refinement sites, including contributing producer threads.
        if (!exact.include(SymbolicHistory.fromTraceFragment(node.delta))) {
          conflict = "incompatible control/event/read-source fragments";
        }
        if (node instanceof Choice choice) {
          todo.add(route.select(choice));
        } else {
          todo.addAll(node.parents);
        }
      }
      Set<Integer> deferredSites = new LinkedHashSet<>();
      Set<SymbolicWriteCatalogue.Key> demands = new LinkedHashSet<>();
      for (var read : deferred) {
        if (read.demand() != null) {
          demands.add(read.demand());
        }
        String event = read.event();
        var sourceSites = occurrenceSites.get(event.substring(0, event.lastIndexOf('/')));
        if (sourceSites == null) {
          throw new IllegalStateException("Deferred read has no CFA provenance: " + event);
        }
        deferredSites.addAll(sourceSites);
      }
      if (!deferred.isEmpty()) {
        conflict = "abstract read sources require refinement";
      }
      return new Recovery(
          conflict == null ? exact.build() : null,
          Set.copyOf(sites),
          seen.size(),
          conflict,
          deferredCandidates(candidateNodes, false),
          deferredCandidates(candidateNodes, true),
          Set.copyOf(deferredSites),
          Set.copyOf(demands));
    } finally {
      RECOVERING.set(wasRecovering);
    }
  }

  private static java.util.function.Supplier<Set<String>> deferredCandidates(
      List<Node> nodes, boolean current) {
    var ancestry = List.copyOf(nodes);
    return com.google.common.base.Suppliers.memoize(
        () -> {
          boolean wasRecovering = recovering();
          RECOVERING.set(true);
          try {
            Set<String> result = new LinkedHashSet<>();
            for (var node : ancestry) {
              result.addAll((current ? node.currentCandidates : node.candidates).get());
            }
            return Set.copyOf(result);
          } finally {
            RECOVERING.set(wasRecovering);
          }
        });
  }
}

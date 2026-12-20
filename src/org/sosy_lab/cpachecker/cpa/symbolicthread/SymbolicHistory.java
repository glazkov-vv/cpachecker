// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import com.google.common.collect.ImmutableSet;
import java.util.AbstractMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.common.collect.PathCopyingPersistentTreeMap;
import org.sosy_lab.common.collect.PersistentMap;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicPathTrace.Node;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;

/** A symbolic causal history, optionally projected, shared by local states and effects. */
final class SymbolicHistory {
  private final Map<String, Event> events;
  private final Map<String, Access> writes;
  private final Map<String, Read> reads;
  private final Map<String, Integer> steps;
  private final Set<Order> order;
  private final Set<BooleanFormula> data;
  private final Map<String, String> atomicEnds;
  private final int hash;
  private final boolean alternatives;
  // Derivation metadata deliberately does not participate in abstract-state equality.
  private final @Nullable Node trace;

  @Nullable Node trace() {
    return trace;
  }

  SymbolicHistory withData(Set<BooleanFormula> replacement) {
    return new SymbolicHistory(
        events,
        writes,
        reads,
        steps,
        order,
        ImmutableSet.copyOf(replacement),
        atomicEnds,
        alternatives,
        trace);
  }

  SymbolicHistory withTrace(@Nullable Node replacement) {
    return new SymbolicHistory(
        events, writes, reads, steps, order, data, atomicEnds, alternatives, replacement);
  }

  /** Source abstraction is valid only when reads use an explicit TOP-memory protocol. */
  SymbolicHistory withProjectedWrites(Map<String, Access> replacement) {
    if (writes.equals(replacement)) {
      return this;
    }
    return new SymbolicHistory(
        events,
        Map.copyOf(replacement),
        reads,
        steps,
        order,
        data,
        atomicEnds,
        alternatives,
        trace);
  }

  /** Replace abstract constraints without recording a derived projection as an exact trace step. */
  SymbolicHistory withProjectedConstraints(
      Map<String, Event> pEvents, Map<String, Read> pReads, Set<Order> pOrder) {
    if (events.equals(pEvents) && reads.equals(pReads) && order.equals(pOrder)) {
      return this;
    }
    return new SymbolicHistory(
        Map.copyOf(pEvents),
        writes,
        Map.copyOf(pReads),
        steps,
        ImmutableSet.copyOf(pOrder),
        data,
        atomicEnds,
        alternatives,
        trace);
  }

  boolean alternatives() {
    return alternatives;
  }

  private SymbolicHistory(
      Map<String, Event> pEvents,
      Map<String, Access> pWrites,
      Map<String, Read> pReads,
      Map<String, Integer> pSteps,
      Set<Order> pOrder,
      Set<BooleanFormula> pData,
      Map<String, String> pAtomicEnds,
      boolean pAlternatives,
      @Nullable Node pTrace) {
    trace = pTrace;
    alternatives = pAlternatives;
    events = pEvents;
    writes = pWrites;
    reads = pReads;
    steps = pSteps;
    order = pOrder;
    data = pData;
    atomicEnds = pAtomicEnds;
    hash = Objects.hash(events, writes, reads, steps, order, data, atomicEnds, alternatives);
  }

  Map<String, Event> events() {
    return events;
  }

  Map<String, Access> writes() {
    return writes;
  }

  Map<String, Read> reads() {
    return reads;
  }

  Map<String, Integer> steps() {
    return steps;
  }

  Set<Order> order() {
    return order;
  }

  Set<BooleanFormula> data() {
    return data;
  }

  Map<String, String> atomicEnds() {
    return atomicEnds;
  }

  @Override
  public int hashCode() {
    return hash;
  }

  @Override
  public boolean equals(@Nullable Object other) {
    if (this == other) {
      return true;
    }
    return other instanceof SymbolicHistory h
        && hash == h.hash
        && alternatives == h.alternatives
        && events.equals(h.events)
        && writes.equals(h.writes)
        && reads.equals(h.reads)
        && steps.equals(h.steps)
        && order.equals(h.order)
        && data.equals(h.data)
        && atomicEnds.equals(h.atomicEnds);
  }

  /** Mutable builder facade over an immutable tree; snapshots never observe later changes. */
  static final class SnapshotMap<K extends Comparable<? super K>, V> extends AbstractMap<K, V> {
    private PersistentMap<K, V> root = PathCopyingPersistentTreeMap.of();

    void reset(Map<K, V> values) {
      if (values instanceof PersistentMap<K, V> persistent) {
        root = persistent;
      } else {
        root = PathCopyingPersistentTreeMap.copyOf(values);
      }
    }

    Map<K, V> snapshot() {
      return root;
    }

    @Override
    public Set<Entry<K, V>> entrySet() {
      return root.entrySet();
    }

    @Override
    public @Nullable V get(@Nullable Object key) {
      return root.get(key);
    }

    @Override
    public boolean containsKey(@Nullable Object key) {
      return root.containsKey(key);
    }

    @Override
    public int size() {
      return root.size();
    }

    @Override
    public @Nullable V put(K key, V value) {
      V old = root.get(key);
      if (!Objects.equals(old, value)) {
        root = root.putAndCopy(key, value);
      }
      return old;
    }
  }

  record Allocation(String object, BitvectorFormula success) {}

  // Lifetime metadata survives control abstraction, even when the description is erased.
  record Event(
      String id, String actor, String description, @Nullable Allocation allocation, boolean spawn) {
    Event(String id, String actor, String description) {
      this(id, actor, description, null, false);
    }
  }

  // For a UF access the location is the BnB region. The address travels with the effect.
  record Access(String event, String location, Formula value, @Nullable BitvectorFormula address) {
    Access(String event, String location, Formula value) {
      this(event, location, value, null);
    }
  }

  record Read(Access access, Set<String> sources) {
    Read {
      sources = ImmutableSet.copyOf(sources);
    }

    Read(Access access, String source) {
      this(access, Set.of(source));
    }

    String source() {
      if (sources.size() != 1) {
        throw new IllegalStateException("Read has alternatives");
      }
      return sources.iterator().next();
    }
  }

  /** Equal skeletons have unconditional, identical occurrences and executable bookkeeping. */
  Object skeleton() {
    Map<String, Access> accesses = new LinkedHashMap<>();
    reads.forEach((id, read) -> accesses.put(id, read.access()));
    return List.of(events, writes, accesses, steps, order, atomicEnds);
  }

  static SymbolicHistory combine(List<SymbolicHistory> histories, FormulaManagerView fmgr) {
    var first = histories.get(0);
    var skeleton = first.skeleton();
    var result = new Builder(first);
    var b = fmgr.getBooleanFormulaManager();
    for (var history : histories) {
      if (!skeleton.equals(history.skeleton())) {
        throw new IllegalArgumentException("Cannot combine different history skeletons");
      }
      result.data.retainAll(history.data);
      history.reads.forEach(
          (id, read) -> {
            Set<String> sources = new LinkedHashSet<>(result.reads.get(id).sources());
            sources.addAll(read.sources());
            result.reads.put(id, new Read(read.access(), sources));
          });
    }
    Set<BooleanFormula> disjuncts = new LinkedHashSet<>();
    for (var history : histories) {
      Set<BooleanFormula> branch = new LinkedHashSet<>(history.data);
      branch.removeAll(result.data);
      history.reads.forEach(
          (id, read) -> {
            if (!read.sources().equals(result.reads.get(id).sources())) {
              branch.add(SymbolicReadEncoding.domain(fmgr, read));
            }
          });
      disjuncts.add(b.and(branch));
    }
    result.data.add(b.or(disjuncts));
    result.alternatives = true;
    var joined = result.build();
    return SymbolicPathTrace.enabled()
        ? joined.withTrace(SymbolicPathTrace.choice(histories))
        : joined;
  }

  record Order(String before, String after) {}

  static SymbolicHistory empty() {
    return new Builder().build();
  }

  static SymbolicHistory fromTraceFragment(SymbolicPathTrace.Fragment f) {
    if (!SymbolicPathTrace.recovering()) {
      throw new IllegalStateException("Exact recovery outside error path");
    }
    return new SymbolicHistory(
        f.events(),
        f.writes(),
        f.reads(),
        f.steps(),
        f.order(),
        f.data(),
        f.atomics(),
        false,
        null);
  }

  /** Empty end means an open atomic section. Its foreign causal predecessors precede its begin. */
  static final class Builder {
    private final java.util.List<SymbolicHistory> traceInputs = new java.util.ArrayList<>();
    private final Map<String, Event> originalEvents = new LinkedHashMap<>();
    boolean alternatives;
    final SnapshotMap<String, Event> events = new SnapshotMap<>();
    final SnapshotMap<String, Access> writes = new SnapshotMap<>();
    final SnapshotMap<String, Read> reads = new SnapshotMap<>();
    final SnapshotMap<String, Integer> steps = new SnapshotMap<>();
    final Set<Order> order = new LinkedHashSet<>();
    final Set<BooleanFormula> data = new LinkedHashSet<>();
    final SnapshotMap<String, String> atomicEnds = new SnapshotMap<>();

    Builder() {}

    Builder(SymbolicHistory history) {
      if (SymbolicPathTrace.enabled()) {
        traceInputs.add(history);
      }
      alternatives = history.alternatives;
      events.reset(history.events);
      writes.reset(history.writes);
      reads.reset(history.reads);
      steps.reset(history.steps);
      atomicEnds.reset(history.atomicEnds);
      order.addAll(history.order);
      data.addAll(history.data);
    }

    // Keep an inactive write and its fresh definitions out of forward SMT and publication.
    // Its event and program order stay in the ordinary history. Recovery visits both fragments.
    void replayOnly(Builder write) {
      if (!SymbolicPathTrace.enabled()) {
        throw new IllegalStateException("Omitting a write requires exact recovery");
      }
      traceInputs.add(write.build());
    }

    boolean include(SymbolicHistory history) {
      if (!compatible(events, history.events)
          || !compatible(writes, history.writes)
          || !compatible(steps, history.steps)) {
        return false;
      }
      for (var read : history.reads.values()) {
        Read old = reads.get(read.access().event());
        if (old != null
            && (!old.access().equals(read.access())
                || java.util.Collections.disjoint(old.sources(), read.sources()))) {
          return false;
        }
      }
      for (var e : history.atomicEnds.entrySet()) {
        String old = atomicEnds.get(e.getKey());
        if (old != null && !old.isEmpty() && !e.getValue().isEmpty() && !old.equals(e.getValue())) {
          return false;
        }
      }
      if (SymbolicPathTrace.enabled()) {
        traceInputs.add(history);
      }
      events.putAll(history.events);
      writes.putAll(history.writes);
      for (var read : history.reads.values()) {
        if (!includeRead(read)) {
          throw new IllegalStateException("Read compatibility changed");
        }
      }
      alternatives |= history.alternatives;
      steps.putAll(history.steps);
      order.addAll(history.order);
      data.addAll(history.data);
      history.atomicEnds.forEach(
          (begin, end) -> {
            if (!end.isEmpty() || !atomicEnds.containsKey(begin)) {
              atomicEnds.put(begin, end);
            }
          });
      return true;
    }

    boolean includeRead(Read read) {
      String id = read.access().event();
      Read old = reads.get(id);
      if (old == null) {
        reads.put(id, read);
        return true;
      }
      if (!old.access().equals(read.access())) {
        return false;
      }
      Set<String> intersection = new LinkedHashSet<>(old.sources());
      intersection.retainAll(read.sources());
      if (intersection.isEmpty()) {
        return false;
      }
      reads.put(id, new Read(read.access(), intersection));
      return true;
    }

    private static <T> boolean compatible(Map<String, T> left, Map<String, T> right) {
      for (var e : right.entrySet()) {
        if (left.containsKey(e.getKey()) && !left.get(e.getKey()).equals(e.getValue())) {
          return false;
        }
      }
      return true;
    }

    void event(String id, String actor, String description, @Nullable String previous) {
      event(id, actor, description, previous, false);
    }

    void event(
        String id,
        String actor,
        String description,
        @Nullable String previous,
        boolean preciseSite) {
      event(id, actor, description, previous, preciseSite, null, false);
    }

    void event(
        String id,
        String actor,
        String description,
        @Nullable String previous,
        boolean preciseSite,
        @Nullable Allocation allocation,
        boolean spawn) {
      // With control abstraction, descriptions cannot remain a hidden branch
      // discriminator. Canonicalize at creation, including intermediate prefixes,
      // so importing a completed abstract effect cannot spuriously conflict.
      var original = new Event(id, actor, description, allocation, spawn);
      if (SymbolicPathTrace.enabled()) {
        originalEvents.put(id, original);
      }
      Event event =
          (SymbolicStatePruning.CONTROL || SymbolicPathPrecision.nativeMode())
                  && !preciseSite
                  && !SymbolicPathTrace.recovering()
              ? new Event(id, actor, "", allocation, spawn)
              : original;
      Event existing = events.putIfAbsent(id, event);
      if (existing != null && !existing.equals(event)) {
        throw new IllegalArgumentException("Conflicting occurrence " + id);
      }
      if (previous != null && !previous.isEmpty()) {
        order.add(new Order(previous, id));
      }
    }

    SymbolicHistory build() {
      Map<String, Integer> abstractSteps = steps.snapshot();
      if ((SymbolicStatePruning.CONTROL || SymbolicPathPrecision.nativeMode())
          && !SymbolicPathTrace.recovering()) {
        Map<String, Integer> tracked = new LinkedHashMap<>();
        steps.forEach(
            (id, site) -> {
              if (SymbolicPathPrecision.site(site)) {
                tracked.put(id, site);
              }
            });
        abstractSteps = Map.copyOf(tracked);
      }
      return new SymbolicHistory(
          events.snapshot(),
          writes.snapshot(),
          reads.snapshot(),
          abstractSteps,
          ImmutableSet.copyOf(order),
          ImmutableSet.copyOf(data),
          atomicEnds.snapshot(),
          alternatives,
          SymbolicPathTrace.capture(this, traceInputs, originalEvents));
    }
  }
}

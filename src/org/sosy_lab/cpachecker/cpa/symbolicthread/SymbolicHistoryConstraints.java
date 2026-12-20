// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import com.google.common.collect.Iterators;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.Iterator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.sosy_lab.common.collect.PathCopyingPersistentTreeMap;
import org.sosy_lab.common.collect.PersistentMap;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BooleanFormula;

/** Persistent constraint sets; extend old encodings with newly introduced interactions only. */
final class SymbolicHistoryConstraints {
  private record Atomic(String end, PersistentMap<String, BooleanFormula> external) {}

  private record Encoding(
      PersistentMap<Integer, BooleanFormula> ordinary, PersistentMap<String, Atomic> atomic) {
    Set<BooleanFormula> constraints() {
      Set<BooleanFormula> result = new LinkedHashSet<>(ordinary.values());
      atomic.values().forEach(section -> result.addAll(section.external().values()));
      return result;
    }
  }

  /**
   * Immutable query over the existing persistent map. Formula IDs are stable for the lifetime of
   * this encoder. Atomic clauses may replace earlier ones or duplicate ordinary clauses, so keep
   * only the extra atomic conjuncts, in the same order as the materialized encoding.
   */
  private final class ConstraintView extends AbstractSet<BooleanFormula> {
    private final PersistentMap<Integer, BooleanFormula> ordinary;
    private final Set<BooleanFormula> extra;

    ConstraintView(Encoding encoding) {
      ordinary = encoding.ordinary();
      if (encoding.atomic().isEmpty()) {
        extra = Set.of();
      } else {
        extra = new LinkedHashSet<>();
        for (var section : encoding.atomic().values()) {
          for (var clause : section.external().values()) {
            if (!ordinaryContains(clause)) {
              extra.add(clause);
            }
          }
        }
      }
    }

    private boolean ordinaryContains(Object clause) {
      Integer id = ids.get(clause);
      return id != null && ordinary.containsKey(id);
    }

    @Override
    public boolean contains(Object clause) {
      return ordinaryContains(clause) || extra.contains(clause);
    }

    @Override
    public int size() {
      return ordinary.size() + extra.size();
    }

    @Override
    public Iterator<BooleanFormula> iterator() {
      var it = ordinary.values().iterator();
      return extra.isEmpty()
          ? it
          : Iterators.unmodifiableIterator(Iterators.concat(it, extra.iterator()));
    }
  }

  private final FormulaManagerView fmgr;
  private final Map<SymbolicHistory, Encoding> encodings = new HashMap<>();
  private final Map<BooleanFormula, Integer> ids = new HashMap<>();
  private long generated;
  private long pairsVisited;
  private long fullBuilds;
  private long deltaBuilds;
  private final boolean indexed =
      !System.getProperty("symbolic.experiment", "baseline").equals("baseline");
  private final boolean lazy;

  long pairsVisited() {
    return pairsVisited;
  }

  long fullBuilds() {
    return fullBuilds;
  }

  long deltaBuilds() {
    return deltaBuilds;
  }

  private static Map<String, List<SymbolicHistory.Access>> writesByLocation(SymbolicHistory h) {
    Map<String, List<SymbolicHistory.Access>> result = new HashMap<>();
    for (var write : h.writes().values()) {
      result.computeIfAbsent(write.location(), unused -> new ArrayList<>()).add(write);
    }
    return result;
  }

  private static Map<String, List<SymbolicHistory.Read>> readsByLocation(SymbolicHistory h) {
    Map<String, List<SymbolicHistory.Read>> result = new HashMap<>();
    for (var read : h.reads().values()) {
      result.computeIfAbsent(read.access().location(), unused -> new ArrayList<>()).add(read);
    }
    return result;
  }

  SymbolicHistoryConstraints(FormulaManagerView pFmgr) {
    this(pFmgr, false);
  }

  SymbolicHistoryConstraints(FormulaManagerView pFmgr, boolean omitCompeting) {
    lazy = omitCompeting;
    fmgr = pFmgr;
    encodings.put(
        SymbolicHistory.empty(),
        new Encoding(PathCopyingPersistentTreeMap.of(), PathCopyingPersistentTreeMap.of()));
  }

  long generated() {
    return generated;
  }

  private BooleanFormula before(String first, String second) {
    var integers = fmgr.getIntegerFormulaManager();
    return integers.lessThan(
        integers.makeVariable("stm.clock." + first), integers.makeVariable("stm.clock." + second));
  }

  private PersistentMap<Integer, BooleanFormula> add(
      PersistentMap<Integer, BooleanFormula> constraints, BooleanFormula formula) {
    generated++;
    if (fmgr.getBooleanFormulaManager().isTrue(formula)) {
      return constraints;
    }
    int id = ids.computeIfAbsent(formula, unused -> ids.size());
    return constraints.putAndCopy(id, formula);
  }

  Set<BooleanFormula> constraints(SymbolicHistory history, SymbolicHistory predecessor) {
    return encode(history, predecessor).constraints();
  }

  Set<BooleanFormula> view(SymbolicHistory history, SymbolicHistory predecessor) {
    return new ConstraintView(encode(history, predecessor));
  }

  private Encoding encode(SymbolicHistory history, SymbolicHistory predecessor) {
    Encoding cached = encodings.get(history);
    if (cached != null) {
      return cached;
    }
    // Most transfers only extend these components. Unrelated/replaced histories use a full build.
    if (history.alternatives() != predecessor.alternatives()
        || !encodings.containsKey(predecessor)
        || !history.events().entrySet().containsAll(predecessor.events().entrySet())
        || !history.writes().entrySet().containsAll(predecessor.writes().entrySet())
        || !history.reads().entrySet().containsAll(predecessor.reads().entrySet())
        || !history.order().containsAll(predecessor.order())
        || !history.data().containsAll(predecessor.data())) {
      predecessor = SymbolicHistory.empty();
    }
    if (predecessor.equals(SymbolicHistory.empty())) {
      fullBuilds++;
    } else {
      deltaBuilds++;
    }
    var locationWrites =
        indexed ? writesByLocation(history) : Map.<String, List<SymbolicHistory.Access>>of();
    var locationReads =
        indexed ? readsByLocation(predecessor) : Map.<String, List<SymbolicHistory.Read>>of();
    var base = encodings.get(predecessor);
    var ordinary = base.ordinary();
    var b = fmgr.getBooleanFormulaManager();
    var integers = fmgr.getIntegerFormulaManager();
    for (var formula : history.data()) {
      if (!predecessor.data().contains(formula)) {
        ordinary = add(ordinary, formula);
      }
    }
    for (String event : history.events().keySet()) {
      if (!predecessor.events().containsKey(event)) {
        ordinary =
            add(
                ordinary,
                integers.greaterOrEquals(
                    integers.makeVariable("stm.clock." + event), integers.makeNumber(0)));
      }
    }
    for (var edge : history.order()) {
      if (!predecessor.order().contains(edge)) {
        ordinary = add(ordinary, before(edge.before(), edge.after()));
      }
    }
    for (var write : history.writes().values()) {
      if (predecessor.writes().containsKey(write.event())) {
        continue;
      }
      if (write.address() != null) {
        ordinary = add(ordinary, SymbolicReadEncoding.store(fmgr, write));
      }
      for (var other :
          indexed
              ? locationWrites.getOrDefault(write.location(), List.of())
              : history.writes().values()) {
        pairsVisited++;
        boolean otherIsNew = !predecessor.writes().containsKey(other.event());
        if (write.location().equals(other.location())
            && !write.event().equals(other.event())
            && (!otherIsNew || write.event().compareTo(other.event()) < 0)) {
          ordinary = add(ordinary, SymbolicReadEncoding.serialization(fmgr, write, other));
        }
      }
      // Crucially, a new write also constrains OLD reads.
      for (var read :
          lazy
              ? List.<SymbolicHistory.Read>of()
              : indexed
                  ? locationReads.getOrDefault(write.location(), List.of())
                  : predecessor.reads().values()) {
        pairsVisited++;
        for (var constraint :
            SymbolicReadEncoding.competing(fmgr, history.alternatives(), read, write)) {
          ordinary = add(ordinary, constraint);
        }
      }
    }
    for (var read : history.reads().values()) {
      if (predecessor.reads().containsKey(read.access().event())) {
        continue;
      }
      for (var constraint : SymbolicReadEncoding.sourceConstraints(fmgr, history, read)) {
        ordinary = add(ordinary, constraint);
      }
      for (var write :
          lazy
              ? List.<SymbolicHistory.Access>of()
              : indexed
                  ? locationWrites.getOrDefault(read.access().location(), List.of())
                  : history.writes().values()) {
        pairsVisited++;
        for (var constraint :
            SymbolicReadEncoding.competing(fmgr, history.alternatives(), read, write)) {
          ordinary = add(ordinary, constraint);
        }
      }
    }
    // Keep atomic constraints separately: closing a section REPLACES its open constraints.
    // This also preserves an identical ordinary constraint if another rule still requires it.
    PersistentMap<String, Atomic> atomic = PathCopyingPersistentTreeMap.of();
    for (var section : history.atomicEnds().entrySet()) {
      String begin = section.getKey();
      String end = section.getValue();
      String actor = history.events().get(begin).actor();
      Atomic old = base.atomic().get(begin);
      boolean sameEnd = old != null && old.end().equals(end);
      PersistentMap<String, BooleanFormula> external =
          sameEnd ? old.external() : PathCopyingPersistentTreeMap.of();
      for (var event : history.events().values()) {
        if (!event.actor().equals(actor) && (!sameEnd || !external.containsKey(event.id()))) {
          generated++;
          external =
              external.putAndCopy(
                  event.id(),
                  end.isEmpty()
                      ? before(event.id(), begin)
                      : b.or(before(event.id(), begin), before(end, event.id())));
        }
      }
      atomic = atomic.putAndCopy(begin, new Atomic(end, external));
    }
    Encoding encoded = new Encoding(ordinary, atomic);
    encodings.put(history, encoded);
    return encoded;
  }
}

// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import org.checkerframework.checker.nullness.qual.Nullable;

/** Experimental exact order checker for unconditional occurrences and fixed read sources. */
final class SymbolicOrderGraph {
  record Result(
      @Nullable Boolean satisfiable,
      int decisions,
      int nodes,
      int memoryChoices,
      int atomicChoices,
      int boundaries) {}

  private record Choice(int a, int b, int c, int d) {}

  private final List<Choice> choices = new ArrayList<>();
  private int decisions;
  private int nodes, memoryChoices, boundaries;
  private static final int LIMIT = 10000;

  static Result check(SymbolicHistory history) {
    return check(history, false);
  }

  static Result checkBoundaries(SymbolicHistory history) {
    return check(history, true);
  }

  private Result result(@Nullable Boolean satisfiable) {
    return new Result(
        satisfiable, decisions, nodes, memoryChoices, choices.size() - memoryChoices, boundaries);
  }

  private static Result check(SymbolicHistory history, boolean sharedBoundaries) {
    var checker = new SymbolicOrderGraph();
    Map<String, Integer> ids = new HashMap<>();
    history.events().keySet().forEach(id -> ids.put(id, ids.size()));
    // Synthetic nodes are private to this query, never program events or CPA states.
    // Only observed writes need a boundary. A write with no ordinary readers acts
    // as its own boundary and introduces no extra ordering choices by itself.
    Map<String, Integer> ends = new java.util.LinkedHashMap<>();
    if (sharedBoundaries) {
      for (var read : history.reads().values()) {
        if (!history.writes().containsKey(read.access().event())) {
          ends.computeIfAbsent(read.source(), unused -> ids.size() + ends.size());
        }
      }
    }
    checker.boundaries = ends.size();
    checker.nodes = ids.size() + ends.size();
    BitSet[] reach = new BitSet[checker.nodes];
    for (int i = 0; i < reach.length; i++) {
      reach[i] = new BitSet(reach.length);
      reach[i].set(i);
    }
    for (var edge : history.order()) {
      if (!add(reach, ids.get(edge.before()), ids.get(edge.after()))) {
        return checker.result(false);
      }
    }
    Map<String, List<SymbolicHistory.Access>> writes = new HashMap<>();
    for (var write : history.writes().values()) {
      writes.computeIfAbsent(write.location(), unused -> new ArrayList<>()).add(write);
    }
    for (var end : ends.entrySet()) {
      add(reach, ids.get(end.getKey()), end.getValue());
    }
    for (var read : history.reads().values()) {
      var source = history.writes().get(read.source());
      if (source == null || !source.location().equals(read.access().location())) {
        throw new IllegalArgumentException("Read without source write");
      }
      int w = ids.get(read.source());
      int r = ids.get(read.access().event());
      if (!add(reach, w, r)) {
        return checker.result(false);
      }
      if (sharedBoundaries && !history.writes().containsKey(read.access().event())) {
        if (!add(reach, r, ends.get(read.source()))) {
          return checker.result(false);
        }
        continue;
      }
      // An indivisible RMW reads and writes at the same event. Keep its original
      // exclusion rule: attaching it before its source's boundary would cycle
      // with the boundary-to-RMW-write edge even for a legal execution.
      for (var other : writes.get(read.access().location())) {
        if (other.event().equals(read.source()) || other.event().equals(read.access().event())) {
          continue; // selected write or own indivisible RMW write
        }
        int u = ids.get(other.event());
        checker.choices.add(new Choice(u, w, r, u));
        checker.memoryChoices++;
      }
    }
    for (var end : ends.entrySet()) {
      int w = ids.get(end.getKey());
      for (var other : writes.get(history.writes().get(end.getKey()).location())) {
        int u = ids.get(other.event());
        if (u == w || (ends.containsKey(other.event()) && u < w)) {
          continue;
        }
        int otherEnd = ends.getOrDefault(other.event(), u);
        // All ordinary readers of w precede u, OR all ordinary readers of u
        // precede w. A single choice replaces every reader/competitor pair.
        checker.choices.add(new Choice(end.getValue(), u, otherEnd, w));
        checker.memoryChoices++;
      }
    }
    for (var section : history.atomicEnds().entrySet()) {
      int begin = ids.get(section.getKey());
      String owner = history.events().get(section.getKey()).actor();
      for (var event : history.events().values()) {
        if (event.actor().equals(owner)) {
          continue;
        }
        int foreign = ids.get(event.id());
        if (section.getValue().isEmpty()) {
          if (!add(reach, foreign, begin)) {
            return checker.result(false);
          }
        } else {
          checker.choices.add(new Choice(foreign, begin, ids.get(section.getValue()), foreign));
        }
      }
    }
    Boolean result = checker.search(reach, 0);
    return checker.result(result);
  }

  // Reachability includes reflexive edges. Strict self-order and cycles are rejected.
  private static boolean add(BitSet[] reach, int a, int b) {
    if (reach[b].get(a)) {
      return false;
    }
    if (reach[a].get(b)) {
      return true;
    }
    for (int i = 0; i < reach.length; i++) {
      if (reach[i].get(a)) {
        reach[i].or(reach[b]);
      }
    }
    return true;
  }

  private @Nullable Boolean search(BitSet[] reach, int depth) {
    Choice split;
    boolean changed;
    do {
      changed = false;
      split = null;
      for (var choice : choices) {
        if ((choice.a() != choice.b() && reach[choice.a()].get(choice.b()))
            || (choice.c() != choice.d() && reach[choice.c()].get(choice.d()))) {
          continue;
        }
        boolean left = !reach[choice.b()].get(choice.a());
        boolean right = !reach[choice.d()].get(choice.c());
        if (!left && !right) {
          return false;
        }
        if (!left) {
          if (!add(reach, choice.c(), choice.d())) {
            return false;
          }
          changed = true;
        } else if (!right) {
          if (!add(reach, choice.a(), choice.b())) {
            return false;
          }
          changed = true;
        } else if (split == null) {
          split = choice;
        }
      }
    } while (changed);
    if (split == null) {
      return true;
    }
    if (depth >= 256 || ++decisions > LIMIT) {
      return null;
    }
    BitSet[] branch = new BitSet[reach.length];
    for (int i = 0; i < reach.length; i++) {
      branch[i] = (BitSet) reach[i].clone();
    }
    add(branch, split.a(), split.b());
    Boolean left = search(branch, depth + 1);
    if (left == null || left) {
      return left;
    }
    add(reach, split.c(), split.d());
    return search(reach, depth + 1);
  }
}

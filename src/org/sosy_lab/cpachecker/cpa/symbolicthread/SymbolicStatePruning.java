// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;

/** Experimental overapproximations. Candidate errors require exact causal-path recovery. */
final class SymbolicStatePruning {
  static final String MODE = System.getProperty("symbolic.pruning", "none");
  static final boolean PREDICATE = MODE.equals("predicate");
  static final boolean CONTROL =
      PREDICATE
          || MODE.equals("control")
          || MODE.equals("data-control")
          || MODE.equals("interface");
  static final boolean SYMBOLIC_WRITES = PREDICATE || MODE.startsWith("value-");
  private static final Set<String> DATA_MODES =
      Set.of("random", "age", "value-all", "value-age", "value-random", "value-exact");
  private final FormulaManagerView fmgr;
  private final Map<Formula, Set<String>> variables = new HashMap<>();
  private final Map<BooleanFormula, Boolean> randomDecisions = new HashMap<>();
  private final int window = Integer.getInteger("symbolic.dataWindow", 4);
  private final int dropPercent = Integer.getInteger("symbolic.dropPercent", 90);
  private final long seed = Long.getLong("symbolic.pruningSeed", 0L);
  private long normalizedWrites, consideredClauses, droppedClauses;
  private long calls, droppedData, droppedReads, droppedLocals, droppedEvents, nanos;

  SymbolicStatePruning(FormulaManagerView pFmgr) {
    fmgr = pFmgr;
    if (!Set.of("none", "data", "control", "data-control", "rf-values", "slice", "interface")
            .contains(MODE)
        && !DATA_MODES.contains(MODE)
        && !PREDICATE) {
      throw new IllegalArgumentException("Unknown symbolic.pruning mode: " + MODE);
    }
    if (window < 0 || dropPercent < 0 || dropPercent > 100) {
      throw new IllegalArgumentException("Invalid data window or drop percentage");
    }
  }

  static boolean enabled() {
    return !MODE.equals("none") || SymbolicPathPrecision.nativeMode();
  }

  private Set<String> names(Formula f) {
    return variables.computeIfAbsent(f, value -> Set.copyOf(fmgr.extractVariableNames(value)));
  }

  /**
   * One stable payload symbol per write occurrence, shared by every imported version. The defining
   * equality enters the trace before pruning, so error-path recovery restores it. Only this
   * equality may be forgotten; event/order/RF identity stays.
   */
  BitvectorFormula writeValue(SymbolicHistory.Builder history, String event, BitvectorFormula rhs) {
    if (!SYMBOLIC_WRITES && !SymbolicPathPrecision.nativeMode()) {
      return rhs;
    }
    var bv = fmgr.getBitvectorFormulaManager();
    int bits = bv.getLength(rhs);
    // Alternative CFA edges can occupy the same unfolding slot while writing
    // different C types. Their SMT declarations must not collide across paths.
    String suffix = bits == 32 ? ".stored" : ".stored" + bits;
    var value = bv.makeVariable(bits, "stm.value." + event + suffix);
    history.data.add(bv.equal(value, rhs));
    normalizedWrites++;
    return value;
  }

  private record Stamp(String actor, int step) {}

  private static Stamp stamp(String step) {
    int slash = step.lastIndexOf('/');
    if (slash < 0) {
      return null;
    }
    try {
      return new Stamp(step.substring(0, slash), Integer.parseInt(step.substring(slash + 1)));
    } catch (NumberFormatException ignored) {
      return null;
    }
  }

  private static Stamp variableStamp(String name) {
    if (!name.startsWith("stm.value.")) {
      return null;
    }
    String rest = name.substring("stm.value.".length());
    for (String marker : new String[] {".local.", ".nondet.", ".uninitialized."}) {
      int at = rest.indexOf(marker);
      if (at >= 0) {
        return stamp(rest.substring(0, at));
      }
    }
    int slash = rest.lastIndexOf('/');
    return slash < 0 ? null : stamp(rest.substring(0, slash));
  }

  private boolean randomDrop(BooleanFormula clause) {
    // Hash the printed clause, never its solver object id or the visitation order.
    // Memoization makes repeated visits cheap and never re-rolls a clause.
    return randomDecisions.computeIfAbsent(
        clause,
        key -> {
          long hash = 0xcbf29ce484222325L ^ seed;
          String text = key.toString();
          for (int i = 0; i < text.length(); i++) {
            hash = (hash ^ text.charAt(i)) * 0x100000001b3L;
          }
          hash ^= hash >>> 33;
          hash *= 0xff51afd7ed558ccdL;
          hash ^= hash >>> 33;
          return Long.remainderUnsigned(hash, 100) < dropPercent;
        });
  }

  private void projectData(SymbolicHistory.Builder history) {
    if (MODE.equals("value-exact")) {
      return;
    }
    Map<String, Integer> latest = new HashMap<>();
    if (MODE.endsWith("age")) {
      history
          .events
          .keySet()
          .forEach(
              id -> {
                int slash = id.lastIndexOf('/');
                Stamp s = slash < 0 ? null : stamp(id.substring(0, slash));
                if (s != null) {
                  latest.merge(s.actor(), s.step(), Math::max);
                }
              });
    }
    Set<BooleanFormula> retained = new LinkedHashSet<>();
    for (var entry : history.data) {
      // Only top-level conjunctions are split. Never delete a disjunct or a
      // negated subformula: those operations need not be overapproximations.
      for (var clause : fmgr.getBooleanFormulaManager().toConjunctionArgs(entry, true)) {
        consideredClauses++;
        var vars = names(clause);
        boolean keep =
            vars.stream().anyMatch(SymbolicPathPrecision::variable)
                || vars.stream()
                    .anyMatch(n -> n.startsWith("stm.clock.") || n.startsWith("stm.rfclock."));
        if (!keep && MODE.endsWith("random")) {
          keep = !randomDrop(clause);
        }
        if (!keep && MODE.endsWith("age")) {
          keep =
              vars.isEmpty()
                  || vars.stream()
                      .anyMatch(
                          n -> {
                            Stamp s = variableStamp(n);
                            return s == null
                                || !latest.containsKey(s.actor())
                                || latest.get(s.actor()) - s.step() < window;
                          });
        }
        if (keep) {
          retained.add(clause);
        } else {
          droppedClauses++;
        }
      }
    }
    history.data.clear();
    history.data.addAll(retained);
  }

  SymbolicThreadState project(SymbolicThreadState state) {
    if (!enabled()) {
      return state;
    }
    long start = System.nanoTime();
    calls++;
    var history = new SymbolicHistory.Builder(state.history());
    Map<String, SymbolicThreadState.Value> locals = state.locals();
    int dataBefore = history.data.size();
    if (DATA_MODES.contains(MODE)) {
      projectData(history);
    } else if (MODE.equals("data") || MODE.equals("data-control")) {
      history.data.removeIf(f -> names(f).stream().noneMatch(SymbolicPathPrecision::variable));
    } else if (MODE.equals("rf-values") && !state.history().alternatives()) {
      // Retain every read's value equality, but forget its source identity/order.
      // Do not touch guarded source alternatives: their correlations need a
      // different abstraction. Every concrete execution still has an image here.
      Map<String, SymbolicHistory.Read> retainedReads = new LinkedHashMap<>();
      for (var read : state.history().reads().values()) {
        if (SymbolicPathPrecision.event(read.access().event())) {
          retainedReads.put(read.access().event(), read);
          continue;
        }
        var source = state.history().writes().get(read.source());
        history.data.add(fmgr.makeEqual(read.access().value(), source.value()));
      }
      droppedReads += history.reads.size() - retainedReads.size();
      history.reads.reset(retainedReads);
    } else if (MODE.equals("slice")) {
      // Callee locals cannot be read after their frame has returned. Keep all
      // active callers, the current function, and any unqualified names.
      Set<String> active = new LinkedHashSet<>();
      if (!state.exited()) {
        active.add(state.node().getFunctionName());
        state.stack().forEach(edge -> active.add(edge.getPredecessor().getFunctionName()));
      }
      locals = new LinkedHashMap<>(state.locals());
      locals
          .keySet()
          .removeIf(
              name ->
                  name.contains("::") && !active.contains(name.substring(0, name.indexOf("::"))));
      droppedLocals += state.locals().size() - locals.size();
      Set<String> needed = new LinkedHashSet<>();
      locals.values().forEach(value -> needed.addAll(names(value.formula())));
      if (state.returned() != null) {
        needed.addAll(names(state.returned().formula()));
      }
      history.writes.values().forEach(write -> needed.addAll(names(write.value())));
      history.reads.values().forEach(read -> needed.addAll(names(read.access().value())));
      // Clock/source selectors can occur in data from alternative histories.
      history.data.forEach(
          f ->
              names(f).stream()
                  .filter(n -> n.startsWith("stm.clock.") || n.startsWith("stm.rfclock."))
                  .forEach(needed::add));
      Set<org.sosy_lab.java_smt.api.BooleanFormula> retained = new LinkedHashSet<>();
      boolean changed;
      do {
        changed = false;
        for (var constraint : history.data) {
          if (retained.contains(constraint)) {
            continue;
          }
          var vars = names(constraint);
          if (vars.isEmpty()
              || vars.stream().anyMatch(needed::contains)
              || vars.stream().anyMatch(SymbolicPathPrecision::variable)) {
            retained.add(constraint);
            changed |= needed.addAll(vars);
          }
        }
      } while (changed);
      history.data.retainAll(retained);
    }
    droppedData += Math.max(0, dataBefore - history.data.size());
    if (MODE.equals("interface")) {
      // CFA-edge markers end in /0. Keep memory/synchronization events, atomic
      // endpoints, and each actor's most recent event. The latter preserves
      // actor bounds and completion/publication endpoints after imports.
      Set<String> keep = new LinkedHashSet<>();
      history.events.keySet().stream().filter(id -> !id.endsWith("/0")).forEach(keep::add);
      history.events.keySet().stream().filter(SymbolicPathPrecision::event).forEach(keep::add);
      keep.addAll(history.writes.keySet());
      keep.addAll(history.reads.keySet());
      keep.addAll(history.atomicEnds.keySet());
      history.atomicEnds.values().stream().filter(id -> !id.isEmpty()).forEach(keep::add);
      if (!state.last().isEmpty()) {
        keep.add(state.last());
      }
      Map<String, String> latest = new LinkedHashMap<>();
      history
          .events
          .values()
          .forEach(e -> latest.merge(e.actor(), e.id(), (a, b) -> occurrenceAfter(a, b) ? a : b));
      keep.addAll(latest.values());
      history.data.forEach(
          f ->
              names(f).stream()
                  .filter(n -> n.startsWith("stm.clock."))
                  .map(n -> n.substring("stm.clock.".length()))
                  .filter(history.events::containsKey)
                  .forEach(keep::add));
      Map<String, java.util.List<String>> next = new LinkedHashMap<>();
      history.order.forEach(
          edge ->
              next.computeIfAbsent(edge.before(), unused -> new java.util.ArrayList<>())
                  .add(edge.after()));
      Set<SymbolicHistory.Order> projected = new LinkedHashSet<>();
      for (String before : keep) {
        var todo = new java.util.ArrayDeque<>(next.getOrDefault(before, java.util.List.of()));
        Set<String> visited = new java.util.HashSet<>();
        while (!todo.isEmpty()) {
          String after = todo.removeFirst();
          if (!visited.add(after)) {
            continue;
          }
          if (keep.contains(after)) {
            projected.add(new SymbolicHistory.Order(before, after));
          } else {
            todo.addAll(next.getOrDefault(after, java.util.List.of()));
          }
        }
      }
      Map<String, SymbolicHistory.Event> retained = new LinkedHashMap<>();
      history.events.forEach(
          (id, event) -> {
            if (keep.contains(id)) {
              retained.put(id, event);
            }
          });
      droppedEvents += history.events.size() - retained.size();
      history.events.reset(retained);
      history.order.clear();
      history.order.addAll(projected);
    }
    var result =
        new SymbolicThreadState(
            state.actor(),
            state.node(),
            state.step(),
            Map.copyOf(locals),
            state.stack(),
            state.handles(),
            state.heldLocks(),
            state.atomicStack(),
            state.pendingWrites(),
            state.last(),
            history.build(),
            state.returned(),
            state.target(),
            state.exited());
    nanos += System.nanoTime() - start;
    return result;
  }

  private static boolean occurrenceAfter(String a, String b) {
    // Occurrence suffixes are actor/step/event. Actors can themselves contain '/'.
    String[] left = a.split("/", 0), right = b.split("/", 0);
    try {
      int ls = Integer.parseInt(left[left.length - 2]);
      int rs = Integer.parseInt(right[right.length - 2]);
      return ls > rs
          || (ls == rs
              && Integer.parseInt(left[left.length - 1])
                  > Integer.parseInt(right[right.length - 1]));
    } catch (NumberFormatException | ArrayIndexOutOfBoundsException ignored) {
      return a.compareTo(b) > 0;
    }
  }

  void printStatistics(PrintStream out) {
    out.println(
        "State pruning mode:              "
            + (SymbolicPathPrecision.nativeMode() ? "predicate" : MODE));
    out.println("Data window:                     " + window);
    out.println("Random drop percentage:          " + dropPercent);
    out.println("Random pruning seed:             " + seed);
    out.println("Normalized write payloads:       " + normalizedWrites);
    out.println("Data conjuncts considered:       " + consideredClauses);
    out.println("Data conjuncts dropped:          " + droppedClauses);
    out.println("State pruning applications:      " + calls);
    out.println("State data clauses pruned:       " + droppedData);
    out.println("State read bindings pruned:      " + droppedReads);
    out.println("Retired local bindings pruned:   " + droppedLocals);
    out.println("Control event nodes pruned:      " + droppedEvents);
    out.printf(java.util.Locale.ROOT, "State pruning time:              %.6fs%n", nanos / 1e9);
  }
}

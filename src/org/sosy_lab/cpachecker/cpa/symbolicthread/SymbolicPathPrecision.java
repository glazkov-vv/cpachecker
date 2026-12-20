// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashSet;
import java.util.Set;

/** Experimental site precision, expanded only from rejected candidate error traces. */
final class SymbolicPathPrecision {
  // Trace builders and the read/source adapters run synchronously inside one CPAAlgorithm pass.
  // Bind their precision for exactly that scope. Independent CPAs never share learned sites.
  private static final ThreadLocal<SymbolicPathPrecision> ACTIVE =
      ThreadLocal.withInitial(() -> new SymbolicPathPrecision(false));

  private final boolean nativeRefinement;
  private Set<Integer> sites = new LinkedHashSet<>();
  private final Set<String> steps = new LinkedHashSet<>();
  private Set<Integer> staged;

  SymbolicPathPrecision(boolean nativeMode) {
    nativeRefinement = nativeMode;
    String path = System.getProperty("symbolic.precision", "");
    if (!path.isEmpty()) {
      try {
        for (String line : Files.readAllLines(Path.of(path))) {
          if (!line.isBlank()
              && !line.startsWith("#")
              && !SymbolicPredicatePrecision.isPrecisionLine(line)) {
            sites.add(Integer.parseInt(line.trim()));
          }
        }
      } catch (java.io.IOException e) {
        throw new IllegalStateException("Cannot read path precision", e);
      }
    }
  }

  interface Binding extends AutoCloseable {
    @Override
    void close();
  }

  Binding bind() {
    var previous = ACTIVE.get();
    ACTIVE.set(this);
    return () -> ACTIVE.set(previous);
  }

  static boolean nativeMode() {
    return ACTIVE.get().nativeRefinement;
  }

  Set<Integer> snapshot() {
    return Set.copyOf(sites);
  }

  void install() {
    if (staged != null) {
      sites = staged;
      staged = null;
    }
    steps.clear();
  }

  static void step(String id, int site) {
    if (ACTIVE.get().sites.contains(site)) {
      ACTIVE.get().steps.add(id);
    }
  }

  static boolean site(int id) {
    return ACTIVE.get().sites.contains(id);
  }

  static boolean event(String id) {
    int slash = id.lastIndexOf('/');
    return slash >= 0 && ACTIVE.get().steps.contains(id.substring(0, slash));
  }

  static boolean variable(String name) {
    if (!name.startsWith("stm.value.")) {
      return false;
    }
    String suffix = name.substring("stm.value.".length());
    for (String marker : new String[] {".local.", ".nondet.", ".uninitialized."}) {
      int at = suffix.indexOf(marker);
      if (at >= 0) {
        return ACTIVE.get().steps.contains(suffix.substring(0, at));
      }
    }
    return event(suffix);
  }

  static int size() {
    return ACTIVE.get().sites.size();
  }

  static int requestRefinement(Set<Integer> sites) {
    Set<Integer> next = new java.util.TreeSet<>(ACTIVE.get().sites);
    next.addAll(sites);
    if (nativeMode()) {
      ACTIVE.get().staged = Set.copyOf(next);
      return next.size() - size();
    }
    String output = System.getProperty("symbolic.refinementOutput", "");
    if (!output.isEmpty()) {
      try {
        var lines = new java.util.ArrayList<>(next.stream().map(Object::toString).toList());
        String old = System.getProperty("symbolic.precision", "");
        if (!old.isEmpty()) {
          Files.readAllLines(Path.of(old)).stream()
              .filter(SymbolicPredicatePrecision::isPrecisionLine)
              .forEach(lines::add);
        }
        Files.write(Path.of(output), lines);
      } catch (java.io.IOException e) {
        throw new IllegalStateException("Cannot write refined precision", e);
      }
    }
    return next.size() - ACTIVE.get().sites.size();
  }
}

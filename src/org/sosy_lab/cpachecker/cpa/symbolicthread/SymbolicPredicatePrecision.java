// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Base64;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.core.defaults.formula.FormulaPrecision;
import org.sosy_lab.cpachecker.core.defaults.formula.ScopedFormulaPrecision;
import org.sosy_lab.cpachecker.util.predicates.abstraction.FormulaAbstraction;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.Formula;

/**
 * Optional control-context precision policy. It never interprets C or changes symbolic transfer.
 */
final class SymbolicPredicatePrecision {
  enum Scope {
    GLOBAL,
    FUNCTION,
    LOCATION
  }

  enum Propagation {
    ORIGIN,
    CAUSAL
  }

  @Options(prefix = "cpa.symbolicThread.predicates")
  private static final class PolicyOptions {
    @Option(secure = true, description = "Control context for learned value predicates")
    private Scope scope = Scope.GLOBAL;

    @Option(
        secure = true,
        description =
            "Place predicates at their origin or compatible cuts on the rejected causal path")
    private Propagation propagation = Propagation.ORIGIN;

    @Option(
        secure = true,
        description = "Boolean predicate combinations or Cartesian implied literals")
    private FormulaAbstraction.Mode abstraction = FormulaAbstraction.Mode.BOOLEAN;

    @Option(
        secure = true,
        description =
            "Maximum refinement rounds preferring current-value predicates before full vocabulary")
    private int currentFirstRounds = 2;
  }

  private final Scope scope;
  private final Propagation propagation;
  private final FormulaAbstraction.Mode mode;
  private final FormulaManagerView fmgr;
  private final int currentFirstRounds;
  private int completedCurrentRounds;
  private Map<String, Map<BooleanFormula, String>> staged;
  private boolean advanceCurrentRound;

  void install() {
    if (staged != null) {
      entries.clear();
      entries.putAll(staged);
      staged = null;
    }
    if (advanceCurrentRound) {
      completedCurrentRounds++;
      advanceCurrentRound = false;
    }
  }

  private static final String ROUND_MARKER = "# current-first-rounds ";
  private final Map<String, Map<BooleanFormula, String>> entries = new LinkedHashMap<>();

  SymbolicPredicatePrecision(
      Configuration config, FormulaManagerView pFmgr, Collection<BooleanFormula> initial)
      throws InvalidConfigurationException {
    fmgr = pFmgr;
    var options = new PolicyOptions();
    config.inject(options);
    currentFirstRounds = options.currentFirstRounds;
    if (currentFirstRounds < 0) {
      throw new InvalidConfigurationException("currentFirstRounds must be nonnegative");
    }
    try {
      scope =
          Scope.valueOf(
              System.getProperty("symbolic.predicateScope", options.scope.name())
                  .toUpperCase(java.util.Locale.ROOT));
      propagation =
          Propagation.valueOf(
              System.getProperty("symbolic.predicatePropagation", options.propagation.name())
                  .toUpperCase(java.util.Locale.ROOT));
      mode = options.abstraction;
      if (mode == FormulaAbstraction.Mode.PROJECT) {
        throw new IllegalArgumentException(
            "Predicate precision requires BOOLEAN or CARTESIAN abstraction");
      }
    } catch (IllegalArgumentException e) {
      throw new InvalidConfigurationException(
          "Predicate scope must be global/function/location; propagation must be origin/causal;"
              + " abstraction must be BOOLEAN/CARTESIAN",
          e);
    }
    initial.forEach(p -> put("", p, encode(fmgr.dumpFormula(p).toString())));
    String input = System.getProperty("symbolic.precision", "");
    try {
      if (!input.isEmpty()) {
        for (String line : Files.readAllLines(Path.of(input))) {
          if (line.startsWith(ROUND_MARKER)) {
            completedCurrentRounds = Integer.parseInt(line.substring(ROUND_MARKER.length()));
          } else if (line.startsWith("predicate ")) {
            add(line.substring(10));
          } else if (line.startsWith("predicate-at ")) {
            add(line.substring(13));
          }
        }
      }
    } catch (IOException | IllegalArgumentException e) {
      throw new InvalidConfigurationException("Cannot initialize value predicates", e);
    }
  }

  String context(CFANode node) {
    return switch (scope) {
      case GLOBAL -> "";
      case FUNCTION -> "function:" + node.getFunctionName();
      case LOCATION -> "location:" + node.getFunctionName() + ":" + node.getNodeNumber();
    };
  }

  Set<String> locate(Set<String> candidates, CFANode node, Collection<Formula> current) {
    String context = context(node);
    if (context.isEmpty()) {
      return candidates;
    }
    Set<String> result = new LinkedHashSet<>();
    candidates.forEach(p -> result.add(encode(context) + " " + p));
    if (propagation == Propagation.CAUSAL) {
      // Only vocabulary is retained here. The supplier is evaluated when this cut belongs
      // to a rejected error's causal ancestry, not by normal transfer or abstraction.
      Set<String> names = new java.util.TreeSet<>();
      current.forEach(term -> names.addAll(fmgr.extractVariableNames(term)));
      result.add("support " + encode(context) + " " + encode(String.join("\n", names)));
    }
    return result;
  }

  ScopedFormulaPrecision snapshot() {
    Map<String, Set<BooleanFormula>> local = new LinkedHashMap<>();
    entries.forEach(
        (key, values) -> {
          if (!key.isEmpty()) {
            local.put(key, values.keySet());
          }
        });
    return new ScopedFormulaPrecision(
        new FormulaPrecision(mode, entries.getOrDefault("", Map.of()).keySet()), local);
  }

  private void put(String context, BooleanFormula predicate, String encoded) {
    entries
        .computeIfAbsent(context, unused -> new LinkedHashMap<>())
        .putIfAbsent(predicate, encoded);
  }

  private void add(String candidate) {
    int separator = candidate.indexOf(' ');
    String context = separator < 0 ? "" : decode(candidate.substring(0, separator));
    String encoded = candidate.substring(separator + 1);
    // Dump spelling may change across solver processes; deduplicate parsed formulas.
    put(context, fmgr.parse(decode(encoded)), encoded);
  }

  int size() {
    return entries.values().stream().mapToInt(Map::size).sum();
  }

  int contexts() {
    return (int) entries.keySet().stream().filter(k -> !k.isEmpty()).count();
  }

  String scopeName() {
    return scope.name().toLowerCase(java.util.Locale.ROOT);
  }

  String propagationName() {
    return propagation.name().toLowerCase(java.util.Locale.ROOT);
  }

  String abstractionName() {
    return mode.name().toLowerCase(java.util.Locale.ROOT);
  }

  /** Persist an expanded precision; the active CPA precision remains immutable until restart. */
  int refineCurrentFirst(Set<String> candidates, Path output) {
    return refineCurrentFirst(candidates, Set::of, output);
  }

  int refineCurrentFirst(
      Set<String> candidates,
      java.util.function.Supplier<Set<String>> recoveredCurrent,
      Path output) {
    int added;
    if (completedCurrentRounds >= currentFirstRounds) {
      added = refine(candidates, output);
      if (added == 0) {
        var all = new LinkedHashSet<>(candidates);
        all.addAll(recoveredCurrent.get());
        added = refine(all, output);
      }
    } else {
      added = preferCurrent(candidates, recoveredCurrent, output);
    }
    advanceCurrentRound = true;
    if (output != null) {
      try {
        var lines = new ArrayList<>(Files.readAllLines(output));
        lines.removeIf(line -> line.startsWith(ROUND_MARKER));
        lines.add(ROUND_MARKER + (completedCurrentRounds + 1));
        Files.write(output, lines);
      } catch (IOException e) {
        throw new IllegalStateException("Cannot write refinement policy progress", e);
      }
    }
    return added;
  }

  private static boolean isOccurrence(String name) {
    String role = decode(name.substring("stm.interface.".length()));
    return role.startsWith("W:") || role.startsWith("A:");
  }

  private int preferCurrent(
      Set<String> candidates,
      java.util.function.Supplier<Set<String>> recoveredCurrent,
      Path output) {
    Set<String> current = new LinkedHashSet<>();
    for (String candidate : candidates) {
      if (candidate.startsWith("support ")) {
        current.add(candidate);
        continue;
      }
      int separator = candidate.indexOf(' ');
      var formula = fmgr.parse(decode(candidate.substring(separator + 1)));
      boolean historical =
          fmgr.extractVariableNames(formula).stream()
              .anyMatch(name -> name.startsWith("stm.interface.") && isOccurrence(name));
      if (!historical) {
        current.add(candidate);
      }
    }
    int added = refine(current, output);
    if (added > 0) {
      return added;
    }
    current.addAll(recoveredCurrent.get());
    added = refine(current, output);
    // When reusable predicates no longer make progress, retain the established exact-history
    // vocabulary as a fallback. This policy changes refinement order, not transfer semantics.
    return added > 0 ? added : refine(candidates, output);
  }

  /** Persist an expanded precision; the active CPA precision remains immutable until restart. */
  int refine(Set<String> candidates, Path output) {
    Map<String, Map<BooleanFormula, String>> saved = new LinkedHashMap<>();
    entries.forEach((key, values) -> saved.put(key, new LinkedHashMap<>(values)));
    int oldSize = size();
    try {
      candidates.stream().filter(s -> !s.startsWith("support ")).forEach(this::add);
      if (propagation == Propagation.CAUSAL && scope != Scope.GLOBAL) {
        Map<BooleanFormula, String> known = new LinkedHashMap<>();
        entries.values().forEach(known::putAll);
        Map<BooleanFormula, Set<String>> variables = new LinkedHashMap<>();
        known.keySet().forEach(p -> variables.put(p, fmgr.extractVariableNames(p)));
        for (String candidate : candidates) {
          if (!candidate.startsWith("support ")) {
            continue;
          }
          int separator = candidate.indexOf(' ', 8);
          String context = decode(candidate.substring(8, separator));
          Set<String> available =
              new LinkedHashSet<>(decode(candidate.substring(separator + 1)).lines().toList());
          known.forEach(
              (predicate, encoded) -> {
                if (available.containsAll(variables.get(predicate))) {
                  put(context, predicate, encoded);
                }
              });
        }
      }
      int added = size() - oldSize;
      // The finally block restores a deep copy. Keep the new maps only until CEGAR commits.
      if (SymbolicPathPrecision.nativeMode()) {
        staged = new LinkedHashMap<>(entries);
      }
      if (output != null) {
        List<String> lines = new ArrayList<>(Files.readAllLines(output));
        lines.removeIf(SymbolicPredicatePrecision::isPrecisionLine);
        entries.forEach(
            (context, values) ->
                values
                    .values()
                    .forEach(
                        p ->
                            lines.add(
                                context.isEmpty()
                                    ? "predicate " + p
                                    : "predicate-at " + encode(context) + " " + p)));
        Files.write(output, lines);
      }
      return added;
    } catch (IOException e) {
      throw new IllegalStateException("Cannot write predicate precision", e);
    } finally {
      entries.clear();
      entries.putAll(saved);
    }
  }

  static boolean isPrecisionLine(String line) {
    return line.startsWith("predicate ") || line.startsWith("predicate-at ");
  }

  private static String encode(String text) {
    return Base64.getUrlEncoder()
        .withoutPadding()
        .encodeToString(text.getBytes(StandardCharsets.UTF_8));
  }

  private static String decode(String text) {
    return new String(Base64.getUrlDecoder().decode(text), StandardCharsets.UTF_8);
  }
}

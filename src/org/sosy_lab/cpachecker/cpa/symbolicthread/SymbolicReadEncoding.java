// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Base64;
import java.util.List;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Access;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Read;
import org.sosy_lab.cpachecker.util.predicates.pathformula.pointeraliasing.BnBEventHeap;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;

/** Scalar reads select a source clock. UF reads select a unique store ID within their region. */
final class SymbolicReadEncoding {
  private SymbolicReadEncoding() {}

  static BooleanFormula selected(FormulaManagerView fmgr, Read read, String source) {
    var i = fmgr.getIntegerFormulaManager();
    // Distinct addresses in one UF region can have equal clocks. A later intersection of
    // source sets must still distinguish an excluded store from a surviving one.
    var id =
        read.access().address() == null
            ? i.makeVariable("stm.clock." + source)
            : i.makeNumber(
                new java.math.BigInteger(1, ("#" + source).getBytes(StandardCharsets.UTF_8)));
    return i.equal(i.makeVariable("stm.rfclock." + read.access().event()), id);
  }

  static BooleanFormula domain(FormulaManagerView fmgr, Read read) {
    List<BooleanFormula> choices = new ArrayList<>();
    for (String source : read.sources()) {
      choices.add(selected(fmgr, read, source));
    }
    return fmgr.getBooleanFormulaManager().or(choices);
  }

  private static BooleanFormula before(FormulaManagerView fmgr, String a, String b) {
    var i = fmgr.getIntegerFormulaManager();
    return i.lessThan(i.makeVariable("stm.clock." + a), i.makeVariable("stm.clock." + b));
  }

  private static String version(Access write) {
    String key = write.location() + "/" + write.event();
    return "stm.heap."
        + Base64.getUrlEncoder()
            .withoutPadding()
            .encodeToString(key.getBytes(StandardCharsets.UTF_8));
  }

  static BooleanFormula sameAddress(FormulaManagerView fmgr, Access a, Access b) {
    var bool = fmgr.getBooleanFormulaManager();
    if (!a.location().equals(b.location())) {
      return bool.makeFalse();
    }
    if (a.address() == null || b.address() == null) {
      return bool.makeBoolean(a.address() == null && b.address() == null);
    }
    return fmgr.makeEqual(a.address(), b.address());
  }

  static BooleanFormula store(FormulaManagerView fmgr, Access write) {
    return BnBEventHeap.store(
        fmgr, version(write), write.address(), (BitvectorFormula) write.value());
  }

  static BooleanFormula serialization(FormulaManagerView fmgr, Access a, Access b) {
    var bool = fmgr.getBooleanFormulaManager();
    var ordered = bool.or(before(fmgr, a.event(), b.event()), before(fmgr, b.event(), a.event()));
    return a.address() == null ? ordered : bool.implication(sameAddress(fmgr, a, b), ordered);
  }

  static List<BooleanFormula> sourceConstraints(
      FormulaManagerView fmgr, SymbolicHistory history, Read read) {
    var b = fmgr.getBooleanFormulaManager();
    List<BooleanFormula> result = new ArrayList<>();
    if (history.alternatives()) {
      result.add(domain(fmgr, read));
    }
    for (String source : read.sources()) {
      Access write = history.writes().get(source);
      if (write == null || !write.location().equals(read.access().location())) {
        throw new IllegalArgumentException("Read without its source effect: " + read);
      }
      var order = before(fmgr, source, read.access().event());
      BooleanFormula value;
      if (write.address() != null) {
        // UF congruence links this load to the selected store at an equal address.
        var loaded =
            BnBEventHeap.load(
                fmgr,
                version(write),
                read.access().address(),
                fmgr.getBitvectorFormulaManager().getLength((BitvectorFormula) write.value()));
        value =
            b.and(
                sameAddress(fmgr, write, read.access()),
                fmgr.makeEqual(loaded, read.access().value()));
      } else {
        value = fmgr.makeEqual(write.value(), read.access().value());
      }
      if (history.alternatives()) {
        var selected = selected(fmgr, read, source);
        result.add(b.implication(selected, order));
        result.add(b.implication(selected, value));
      } else {
        result.add(order);
        result.add(value);
      }
    }
    return result;
  }

  static List<BooleanFormula> competing(
      FormulaManagerView fmgr, boolean alternatives, Read read, Access write) {
    var b = fmgr.getBooleanFormulaManager();
    List<BooleanFormula> result = new ArrayList<>();
    if (!write.location().equals(read.access().location())
        || write.event().equals(read.access().event())) {
      return result;
    }
    for (String source : read.sources()) {
      if (!write.event().equals(source)) {
        var latest =
            b.or(
                before(fmgr, write.event(), source),
                before(fmgr, read.access().event(), write.event()));
        if (write.address() != null) {
          latest = b.implication(sameAddress(fmgr, write, read.access()), latest);
        }
        result.add(alternatives ? b.implication(selected(fmgr, read, source), latest) : latest);
      }
    }
    return result;
  }
}

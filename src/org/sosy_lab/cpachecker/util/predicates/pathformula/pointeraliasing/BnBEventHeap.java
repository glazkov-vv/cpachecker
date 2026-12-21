// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.util.predicates.pathformula.pointeraliasing;

import java.io.PrintStream;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.log.LogManager;
import org.sosy_lab.cpachecker.cfa.CFA;
import org.sosy_lab.cpachecker.cfa.types.c.CType;
import org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.FormulaType;

/**
 * Adapter for concurrent SSA. A version is a single write occurrence. Only the written address is
 * defined in that version. A read selects a version via reads-from and must establish address
 * equality. Unchanged addresses keep their own latest source.
 */
public final class BnBEventHeap {
  private final TypeHandlerWithPointerAliasing types;
  private final BnBRegionManager regions;

  public BnBEventHeap(CFA cfa, Configuration config, LogManager logger)
      throws InvalidConfigurationException {
    types =
        new TypeHandlerWithPointerAliasing(
            logger, cfa.getMachineModel(), new FormulaEncodingWithPointerAliasingOptions(config));
    regions =
        CToFormulaConverterWithPointerAliasing.buildBnBMemoryRegions(
            cfa.getVarClassification(), types);
  }

  public String region(CType type) {
    return regions.getPointerAccessName(regions.makeMemoryRegion(types.simplifyType(type)));
  }

  public String region(CType owner, CType type, String field) {
    return regions.getPointerAccessName(
        regions.makeMemoryRegion(types.simplifyType(owner), types.simplifyType(type), field));
  }

  public void printStatistics(PrintStream out) {
    regions.printStatistics(out);
  }

  public static BooleanFormula store(
      FormulaManagerView fmgr, String version, BitvectorFormula address, BitvectorFormula value) {
    return new SMTHeapWithUninterpretedFunctionCalls(fmgr)
        .makePointerAssignment(version, fmgr.getFormulaType(value), 0, 1, address, value);
  }

  public static BitvectorFormula load(
      FormulaManagerView fmgr, String version, BitvectorFormula address, int width) {
    return new SMTHeapWithUninterpretedFunctionCalls(fmgr)
        .makePointerDereference(version, FormulaType.getBitvectorTypeWithSize(width), 1, address);
  }
}

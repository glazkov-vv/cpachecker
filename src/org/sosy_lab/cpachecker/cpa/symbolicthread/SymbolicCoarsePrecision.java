// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;

/** Policy shared by transfer, source projection, precision adjustment and refinement. */
@Options(prefix = "cpa.symbolicThread")
final class SymbolicCoarsePrecision {
  enum Mode {
    OFF,
    FRONTIER,
    CAUSAL,
    BATCH
  }

  @Option(
      secure = true,
      description = "Collapse source-free histories and optionally refine entire causal paths")
  private Mode coarsePrecision = Mode.OFF;

  @Option(
      secure = true,
      description =
          "Restart after this many rejected candidates with precision growth (0 = unlimited)")
  private int batchSize = 0;

  @Option(
      secure = true,
      description = "Project value constraints every N completed local CFA steps in block mode")
  private int coarseBlockSize = 1;

  @Option(
      secure = true,
      description = "Keep the local value block schedule after site refinement in BATCH mode")
  private boolean persistentBlocks = false;

  SymbolicCoarsePrecision(Configuration config) throws InvalidConfigurationException {
    config.inject(this);
    if (batchSize < 0 || coarseBlockSize < 1) {
      throw new InvalidConfigurationException(
          "batchSize must be nonnegative and coarseBlockSize positive");
    }
    if (!batch() && (batchSize != 0 || coarseBlockSize != 1 || persistentBlocks)) {
      throw new InvalidConfigurationException(
          "batchSize, coarseBlockSize and persistentBlocks require coarsePrecision=BATCH");
    }
  }

  boolean enabled() {
    return coarsePrecision != Mode.OFF;
  }

  boolean frontier() {
    return enabled() && SymbolicPathPrecision.size() == 0;
  }

  boolean batch() {
    return coarsePrecision == Mode.BATCH;
  }

  boolean full(long rejected, int newSites) {
    // Cutting off with an unchanged precision could hide later candidates and stall refinement.
    return batch() && batchSize > 0 && rejected >= batchSize && newSites > 0;
  }

  boolean retainData(int step) {
    // Refined cuts already bypass projection. Keep the same per-thread boundaries for
    // untracked cuts without prolonging TOP memory or initial history abstraction.
    return batch() && (persistentBlocks || frontier()) && step % coarseBlockSize != 0;
  }

  void printStatistics(java.io.PrintStream out) {
    if (batch()) {
      out.println("Refinement batch size:           " + batchSize);
      out.println("Coarse value block size:         " + coarseBlockSize);
      out.println("Persistent value blocks:         " + persistentBlocks);
    }
  }

  boolean causal() {
    return coarsePrecision == Mode.CAUSAL || batch();
  }

  boolean deferMutex() {
    return frontier() || causal();
  }

  Mode mode() {
    return coarsePrecision;
  }
}

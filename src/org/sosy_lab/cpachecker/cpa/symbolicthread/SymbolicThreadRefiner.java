// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.cpachecker.core.interfaces.ConfigurableProgramAnalysis;
import org.sosy_lab.cpachecker.core.interfaces.Refiner;
import org.sosy_lab.cpachecker.core.interfaces.StateSpacePartition;
import org.sosy_lab.cpachecker.core.reachedset.ReachedSet;
import org.sosy_lab.cpachecker.util.AbstractStates;
import org.sosy_lab.cpachecker.util.CPAs;

/** Commit the precision proposed by exact validation of rejected symbolic candidates. */
public final class SymbolicThreadRefiner implements Refiner.WithPendingRefinement {
  private final ConfigurableProgramAnalysis analysis;
  private final SymbolicThreadCPA cpa;

  public static Refiner create(ConfigurableProgramAnalysis analysis)
      throws InvalidConfigurationException {
    var cpa =
        CPAs.retrieveCPAOrFail(analysis, SymbolicThreadCPA.class, SymbolicThreadRefiner.class);
    if (!cpa.cegar) {
      throw new InvalidConfigurationException("SymbolicThreadRefiner requires symbolic CEGAR");
    }
    cpa.refinerRegistered = true;
    return new SymbolicThreadRefiner(analysis, cpa);
  }

  private SymbolicThreadRefiner(ConfigurableProgramAnalysis pAnalysis, SymbolicThreadCPA pCpa) {
    analysis = pAnalysis;
    cpa = pCpa;
  }

  @Override
  public boolean hasPendingRefinement() {
    return cpa.transfer.pendingRefinement();
  }

  @Override
  public boolean performRefinement(ReachedSet reached) throws InterruptedException {
    if (!hasPendingRefinement()) {
      return false;
    }
    var root = reached.getFirstState();
    var location = AbstractStates.extractLocation(root);
    var partition = StateSpacePartition.getDefaultPartition();
    var previous = reached.getPrecision(root);
    var binding = cpa.pathPrecision.bind();
    try (binding) {
      cpa.installPrecision();
      var next = analysis.getInitialPrecision(location, partition);
      if (next.equals(previous)) {
        return false;
      }
      // Discard all coverage and effect pairings, including consumers in other threads.
      if (cpa.transfer.reuse != null
          && previous instanceof SymbolicThreadPrecision oldPrecision
          && next instanceof SymbolicThreadPrecision newPrecision
          && root instanceof org.sosy_lab.cpachecker.cpa.arg.ARGState arg
          && arg.getWrappedState() instanceof SymbolicThreadModularState) {
        cpa.transfer.reuse.restart(reached, oldPrecision, newPrecision, cpa.transfer);
      } else {
        reached.clear();
        reached.add(analysis.getInitialState(location, partition), next);
      }
    }
    return true;
  }
}

// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.util.Collection;
import java.util.logging.Level;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.log.LogManager;
import org.sosy_lab.cpachecker.core.algorithm.Algorithm;
import org.sosy_lab.cpachecker.core.algorithm.CPAAlgorithm;
import org.sosy_lab.cpachecker.core.interfaces.ConfigurableProgramAnalysis;
import org.sosy_lab.cpachecker.core.interfaces.Statistics;
import org.sosy_lab.cpachecker.core.interfaces.StatisticsProvider;
import org.sosy_lab.cpachecker.core.reachedset.ReachedSet;
import org.sosy_lab.cpachecker.exceptions.CPAException;

/** Revisit consumers when new effects arrive; an empty ordinary CPA waitlist is not yet closure. */
public final class SymbolicThreadAlgorithm implements Algorithm, StatisticsProvider {
  private final SymbolicThreadCPA cpa;
  private final CPAAlgorithm local;
  private final LogManager logger;
  private final ShutdownNotifier shutdown;

  public SymbolicThreadAlgorithm(
      ConfigurableProgramAnalysis analysis,
      Configuration config,
      LogManager pLogger,
      ShutdownNotifier pShutdown)
      throws InvalidConfigurationException {
    var symbolic = org.sosy_lab.cpachecker.util.CPAs.retrieveCPA(analysis, SymbolicThreadCPA.class);
    if (symbolic == null) {
      throw new InvalidConfigurationException(
          "Symbolic thread algorithm requires standalone SymbolicThreadCPA");
    }
    if (symbolic.transfer.threadModularEffects()
        != (analysis instanceof org.sosy_lab.cpachecker.cpa.threadmodular.ThreadModularCPA)) {
      throw new InvalidConfigurationException(
          "Explicit pending effects require ThreadModularCPA wrapping ARGCPA/SymbolicThreadCPA");
    }
    cpa = symbolic;
    logger = pLogger;
    shutdown = pShutdown;
    local = CPAAlgorithm.create(analysis, logger, config, shutdown);
  }

  @Override
  public AlgorithmStatus run(ReachedSet reached) throws CPAException, InterruptedException {
    if (cpa.transfer.threadModularEffects()) {
      if (!(reached instanceof org.sosy_lab.cpachecker.core.reachedset.ThreadModularReachedSet)) {
        throw new CPAException("Pending effects require the thread-modular reached set");
      }
      if (cpa.cegar && !cpa.refinerRegistered) {
        throw new CPAException("Symbolic CEGAR requires SymbolicThreadRefiner");
      }
      var binding = cpa.pathPrecision.bind();
      try (binding) {
        cpa.transfer.beginRound();
        long start = System.nanoTime();
        var status = local.run(reached);
        if (cpa.cegar) {
          cpa.recordPass(reached.size(), System.nanoTime() - start);
          // CEGAR accumulates status across passes. Only the final pass decides completeness.
          if (cpa.transfer.pendingRefinement()) {
            return status;
          }
        }
        return cpa.transfer.hasWitness() || cpa.transfer.incompleteReasons().isEmpty()
            ? status
            : status.withSound(false);
      }
    }
    while (true) {
      shutdown.shutdownIfNecessary();
      long version = cpa.transfer.effectVersion();
      cpa.transfer.beginRound();
      var status = local.run(reached);
      if (cpa.transfer.hasWitness()) {
        return status;
      }
      if (cpa.transfer.effectVersion() == version || cpa.transfer.exhaustedStates()) {
        if (!cpa.transfer.incompleteReasons().isEmpty()) {
          logger.log(
              Level.WARNING,
              "Symbolic thread exploration incomplete:",
              cpa.transfer.incompleteReasons());
        }
        return status.withSound(cpa.transfer.incompleteReasons().isEmpty());
      }
      for (var waiting : cpa.transfer.consumers()) {
        if (reached.contains(waiting)) {
          reached.reAddToWaitlist(waiting);
        }
      }
    }
  }

  @Override
  public void collectStatistics(Collection<Statistics> stats) {
    local.collectStatistics(stats);
  }
}

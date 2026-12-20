// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.io.PrintStream;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.common.configuration.Configuration;
import org.sosy_lab.common.configuration.InvalidConfigurationException;
import org.sosy_lab.common.configuration.Option;
import org.sosy_lab.common.configuration.Options;
import org.sosy_lab.common.log.LogManager;
import org.sosy_lab.cpachecker.cfa.CFA;
import org.sosy_lab.cpachecker.cfa.model.CFANode;
import org.sosy_lab.cpachecker.core.CPAcheckerResult.Result;
import org.sosy_lab.cpachecker.core.defaults.AbstractCPA;
import org.sosy_lab.cpachecker.core.defaults.AutomaticCPAFactory;
import org.sosy_lab.cpachecker.core.defaults.BreakOnTargetsPrecisionAdjustment;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.CPAFactory;
import org.sosy_lab.cpachecker.core.interfaces.PrecisionAdjustment;
import org.sosy_lab.cpachecker.core.interfaces.StateSpacePartition;
import org.sosy_lab.cpachecker.core.interfaces.Statistics;
import org.sosy_lab.cpachecker.core.interfaces.StatisticsProvider;
import org.sosy_lab.cpachecker.core.interfaces.TransferRelation;
import org.sosy_lab.cpachecker.core.reachedset.UnmodifiableReachedSet;
import org.sosy_lab.cpachecker.util.predicates.pathformula.pointeraliasing.BnBEventHeap;
import org.sosy_lab.cpachecker.util.predicates.smt.Solver;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;

/** Local symbolic execution with write/termination effects and optional experimental pruning. */
@Options(prefix = "cpa.symbolicThread")
public final class SymbolicThreadCPA extends AbstractCPA
    implements StatisticsProvider,
        AutoCloseable,
        org.sosy_lab.cpachecker.core.interfaces.ConfigurableProgramAnalysisTM {

  @Option(secure = true, description = "Maximum CFA steps per thread; exhaustion yields UNKNOWN")
  private int maxSteps = 128;

  @Option(
      secure = true,
      description = "Maximum events per composed history; exhaustion yields UNKNOWN")
  private int maxEvents = 512;

  @Option(
      secure = true,
      description = "Maximum actors per composed history; exhaustion yields UNKNOWN")
  private int maxThreads = 8;

  @Option(secure = true, description = "Maximum distinct local states; exhaustion yields UNKNOWN")
  private int maxStates = 20000;

  @Option(secure = true, description = "Reuse a persistent solver context for feasibility checks")
  private boolean reuseSolver = true;

  @Option(
      secure = true,
      description = "Reuse common constraint prefixes with push/pop for joint SMT feasibility")
  private boolean usePrefixSolver = false;

  @Option(
      secure = true,
      description = "Reuse persistent constraint sets and encode only history deltas")
  private boolean reuseConstraints = true;

  @Option(
      secure = true,
      description = "Reset the persistent solver after this many asserted constraints")
  private int solverResetAfter = 50000;

  @Option(
      secure = true,
      description = "Cache assumption UNSAT cores (disabled for SMTInterpol's legacy API)")
  private boolean reuseUnsatCores = true;

  @Option(
      secure = true,
      description = "Prototype: combine same-skeleton successor histories exactly")
  private boolean combineAlternatives = false;

  @Option(
      secure = true,
      description = "Use explicit pending accesses and ThreadModularCPA projections")
  private boolean threadModularEffects = false;

  @Option(secure = true, description = "Prototype typed shared objects and pre-thread allocations")
  private boolean sharedMemory = false;

  @Option(
      secure = true,
      description = "Use BnB regions, symbolic addresses and event-versioned UF memory")
  private boolean bnbHeap = false;

  @Option(
      secure = true,
      description =
          "Abstract untracked ordinary reads to TOP memory; refine sources on candidate errors")
  private boolean abstractUntrackedReads = false;

  @Option(
      secure = true,
      description = "Omit unobservable write sources when all ordinary reads consume TOP memory")
  private boolean abstractUnobservedSources = false;

  @Options(prefix = "solver")
  private static final class SolverOptions {
    @Option(secure = true, description = "Solver backend used by the symbolic thread analysis")
    private Solvers solver = Solvers.MATHSAT5;
  }

  @Option(secure = true, description = "Deliver only new effects to subscribed edge continuations")
  private boolean reuseEffects = true;

  @Options(prefix = "analysis")
  private static final class AlgorithmOptions {
    @Option(
        secure = true,
        name = "algorithm.symbolicThread",
        description = "Enable the symbolic thread effect fixed point")
    private boolean enabled = false;

    @Option(
        secure = true,
        name = "algorithm.CEGAR",
        description = "Use CEGAR with symbolic predicate abstraction")
    private boolean cegar = false;

    @Option(
        secure = true,
        name = "threadOperationsTransform",
        description = "SymbolicThreadCPA requires original pthread call edges")
    private boolean transformedThreads = false;
  }

  @Options(prefix = "cpa.predicate")
  private static final class EncodingOptions {
    @Option(secure = true, description = "SymbolicThreadCPA requires exact bitvector data")
    private String encodeBitvectorAs = "BITVECTOR";

    @Option(secure = true, description = "SymbolicThreadCPA requires integer event clocks")
    private String encodeIntegerAs = "INTEGER";
  }

  @Option(secure = true, description = "Join matching RUN histories after mutex acquisition")
  private boolean mergeAfterLock = false;

  @Option(secure = true, description = "Join matching public write histories at projection")
  private boolean mergePublications = false;

  @Option(secure = true, description = "Reuse unchanged symbolic states between CEGAR iterations")
  private boolean reuseRefinedStates = true;

  final boolean cegar;
  boolean refinerRegistered;
  final SymbolicPathPrecision pathPrecision;
  private final SymbolicCoarsePrecision coarse;
  private final SymbolicThreadMerge merge;
  private final Solver solver;
  private final SymbolicPredicateDomain predicateDomain;
  final SymbolicThreadTransfer transfer;
  private final SymbolicThreadApplyOperator applyOperator;
  private final SymbolicMemoryAbstraction memoryAbstraction;

  public static CPAFactory factory() {
    return AutomaticCPAFactory.forType(SymbolicThreadCPA.class);
  }

  private SymbolicThreadCPA(
      Configuration config, LogManager logger, ShutdownNotifier shutdown, CFA cfa)
      throws InvalidConfigurationException {
    super("sep", "equals", null);
    config.inject(this);
    AlgorithmOptions algorithms = new AlgorithmOptions();
    config.inject(algorithms);
    cegar = algorithms.cegar;
    boolean predicates = cegar || SymbolicStatePruning.PREDICATE;
    if (cegar
        && (!threadModularEffects
            || combineAlternatives
            || (sharedMemory && !bnbHeap)
            || (SymbolicStatePruning.enabled() && !SymbolicStatePruning.PREDICATE))) {
      throw new InvalidConfigurationException(
          "Symbolic CEGAR requires thread-modular predicate abstraction and separate histories");
    }
    pathPrecision = new SymbolicPathPrecision(cegar);
    coarse = new SymbolicCoarsePrecision(config);
    if (coarse.enabled()
        && (!bnbHeap || !abstractUntrackedReads || !abstractUnobservedSources || !predicates)) {
      throw new InvalidConfigurationException(
          "Coarse precision requires BnB predicate refinement with abstract reads and sources");
    }
    if ((mergeAfterLock || mergePublications) && !bnbHeap) {
      throw new InvalidConfigurationException(
          "Guarded CPA merges require the BnB joint SMT configuration");
    }
    if (bnbHeap) {
      sharedMemory = true;
      String experiment = System.getProperty("symbolic.experiment", "baseline");
      if (!threadModularEffects
          || combineAlternatives
          || (SymbolicStatePruning.enabled() && !SymbolicStatePruning.PREDICATE)
          || !Set.of("baseline", "indexed").contains(experiment)
          || !"history".equals(System.getProperty("symbolic.forwardChecks", "history"))
          || !"none".equals(System.getProperty("symbolic.historyAbstraction", "none"))
          || Boolean.getBoolean("symbolic.projectValueQueries")) {
        throw new InvalidConfigurationException(
            "BnB UF requires thread-modular joint SMT (baseline/indexed), separate histories, "
                + "full order and none/predicate pruning");
      }
    }
    if (!bnbHeap
        && sharedMemory
        && (!threadModularEffects
            || SymbolicStatePruning.enabled()
            || combineAlternatives
            || abstractUntrackedReads)) {
      throw new InvalidConfigurationException(
          "Shared memory currently requires exact thread-modular execution without"
              + " alternatives/pruning");
    }
    if (abstractUnobservedSources && !abstractUntrackedReads) {
      throw new InvalidConfigurationException(
          "Source abstraction requires abstractUntrackedReads=true");
    }
    if (abstractUntrackedReads && (!threadModularEffects || !predicates)) {
      throw new InvalidConfigurationException(
          "Abstract reads require thread-modular predicate pruning");
    }
    try {
      if (SymbolicHistoryAbstraction.configuredMode() != SymbolicHistoryAbstraction.Mode.NONE
          && !predicates) {
        throw new InvalidConfigurationException(
            "History abstraction requires symbolic.pruning=predicate");
      }
    } catch (IllegalArgumentException e) {
      throw new InvalidConfigurationException(e.getMessage(), e);
    }
    if (SymbolicStatePruning.enabled() && combineAlternatives) {
      throw new InvalidConfigurationException(
          "Path-pruning prototype currently requires separate histories");
    }
    if (maxSteps < 1 || maxEvents < 1 || maxThreads < 1 || maxStates < 1 || solverResetAfter < 1) {
      throw new InvalidConfigurationException("Symbolic thread bounds must be positive");
    }

    if (!algorithms.enabled) {
      throw new InvalidConfigurationException(
          "SymbolicThreadCPA requires its effect fixed-point algorithm");
    }

    if (algorithms.transformedThreads) {
      throw new InvalidConfigurationException(
          "SymbolicThreadCPA requires analysis.threadOperationsTransform=false");
    }
    EncodingOptions encoding = new EncodingOptions();
    config.inject(encoding);
    if (!encoding.encodeBitvectorAs.equals("BITVECTOR")
        || !encoding.encodeIntegerAs.equals("INTEGER")) {
      throw new InvalidConfigurationException(
          "SymbolicThreadCPA requires exact BITVECTOR data and INTEGER clocks");
    }
    SolverOptions solverOptions = new SolverOptions();
    config.inject(solverOptions);
    // This JavaSMT version leaves stale assumption annotations in SMTInterpol's core API.
    // Its ordinary incremental assumption checks are supported and remain useful.
    boolean useCores = reuseUnsatCores && solverOptions.solver != Solvers.SMTINTERPOL;
    solver = Solver.create(config, logger, shutdown);
    predicateDomain =
        predicates
            ? new SymbolicPredicateDomain(solver, config, logger, shutdown, cfa, bnbHeap)
            : null;
    if (predicateDomain != null
        && predicateDomain.catalogue.incremental()
        && (!cegar || !coarse.causal())) {
      solver.close();
      throw new InvalidConfigurationException(
          "Incremental write catalogues require native CEGAR with CAUSAL or BATCH precision");
    }
    if (predicateDomain != null
        && predicateDomain.constraints.enabled()
        && (!cegar || !coarse.causal())) {
      solver.close();
      throw new InvalidConfigurationException(
          "Constraint precision requires native CEGAR with CAUSAL or BATCH precision");
    }
    merge =
        mergeAfterLock || mergePublications
            ? new SymbolicThreadMerge(
                predicateDomain == null ? super.getAbstractDomain() : predicateDomain,
                solver.getFormulaManager(),
                mergeAfterLock,
                mergePublications)
            : null;
    transfer =
        new SymbolicThreadTransfer(
            cfa,
            solver,
            shutdown,
            maxSteps,
            maxEvents,
            maxThreads,
            maxStates,
            new SymbolicHistorySolver(
                solver, reuseSolver, reuseConstraints, useCores, solverResetAfter, usePrefixSolver),
            reuseEffects,
            combineAlternatives,
            threadModularEffects,
            predicateDomain,
            sharedMemory,
            bnbHeap ? new BnBEventHeap(cfa, config, logger) : null);
    if (cegar && reuseRefinedStates) {
      transfer.reuse = new SymbolicStateReuse();
    }
    applyOperator = new SymbolicThreadApplyOperator(solver.getFormulaManager());
    memoryAbstraction =
        abstractUntrackedReads
            ? new SymbolicMemoryAbstraction(
                transfer,
                SymbolicPathPrecision::event,
                coarse.deferMutex(),
                predicateDomain.catalogue)
            : null;
  }

  @Override
  public org.sosy_lab.cpachecker.core.interfaces.ApplyOperator getApplyOperator() {
    return applyOperator;
  }

  @Override
  public org.sosy_lab.cpachecker.core.interfaces.MergeOperator getMergeOperator() {
    return merge == null ? super.getMergeOperator() : merge;
  }

  @Override
  public org.sosy_lab.cpachecker.core.interfaces.AbstractDomain getAbstractDomain() {
    if (merge != null) {
      return merge;
    }
    return predicateDomain == null ? super.getAbstractDomain() : predicateDomain;
  }

  @Override
  public org.sosy_lab.cpachecker.core.interfaces.StopOperator getStopOperator() {
    if (merge != null) {
      return new org.sosy_lab.cpachecker.core.defaults.StopSepOperator(merge);
    }
    return predicateDomain == null
        ? super.getStopOperator()
        : new org.sosy_lab.cpachecker.core.defaults.StopSepOperator(predicateDomain);
  }

  @Override
  public TransferRelation getTransferRelation() {
    return memoryAbstraction == null ? transfer : memoryAbstraction;
  }

  @Override
  public PrecisionAdjustment getPrecisionAdjustment() {
    var targetPolicy = new BreakOnTargetsPrecisionAdjustment(1, -1);
    return predicateDomain == null
        ? targetPolicy
        : predicateDomain.precisionAdjustment(targetPolicy);
  }

  @Override
  public org.sosy_lab.cpachecker.core.interfaces.Precision getInitialPrecision(
      CFANode node, StateSpacePartition partition) throws InterruptedException {
    if (cegar) {
      return new SymbolicThreadPrecision(
          pathPrecision.snapshot(),
          predicateDomain.initialPrecision(),
          predicateDomain.constraints.snapshot(),
          predicateDomain.catalogue.snapshot());
    }
    return predicateDomain == null
        ? super.getInitialPrecision(node, partition)
        : predicateDomain.initialPrecision();
  }

  @Override
  public AbstractState getInitialState(CFANode node, StateSpacePartition partition) {
    var initial =
        new SymbolicThreadState(
            "main",
            node,
            0,
            Map.of(),
            List.of(),
            Map.of(),
            Set.of(),
            List.of(),
            Set.of(),
            "",
            SymbolicHistory.empty(),
            null,
            false,
            false);
    return threadModularEffects ? SymbolicThreadModularState.run(initial) : initial;
  }

  void installPrecision() {
    pathPrecision.install();
    predicateDomain.installPrecision();
    if (memoryAbstraction != null) {
      memoryAbstraction.restart(coarse.deferMutex());
    }
    if (merge != null) {
      merge.restart();
    }
    transfer.restart();
  }

  void recordPass(int reached, long nanos) {
    transfer.recordPass(
        reached,
        nanos,
        memoryAbstraction == null ? 0 : memoryAbstraction.abstractLocks(),
        merge == null ? "" : merge.passStatistics());
  }

  @Override
  public void collectStatistics(Collection<Statistics> stats) {
    stats.add(
        new Statistics() {
          @Override
          public String getName() {
            return "Symbolic thread effects (experimental value abstraction: "
                + (cegar ? "predicate" : SymbolicStatePruning.MODE)
                + ")";
          }

          @Override
          public void printStatistics(
              PrintStream out, Result result, UnmodifiableReachedSet reached) {
            var binding = pathPrecision.bind();
            try (binding) {
              transfer.printStatistics(out);
            }
            if (merge != null) {
              merge.printStatistics(out);
            }
            if (memoryAbstraction != null) {
              memoryAbstraction.printStatistics(out);
            }
            if (threadModularEffects) {
              applyOperator.printStatistics(out);
            }
          }
        });
  }

  @Override
  public void close() {
    transfer.close();
    solver.close();
  }
}

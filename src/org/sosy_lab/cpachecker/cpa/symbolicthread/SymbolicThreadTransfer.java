// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.PrintStream;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collection;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.common.ShutdownNotifier;
import org.sosy_lab.cpachecker.cfa.CFA;
import org.sosy_lab.cpachecker.cfa.ast.c.CAssignment;
import org.sosy_lab.cpachecker.cfa.ast.c.CBinaryExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CCastExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CCharLiteralExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CExpressionStatement;
import org.sosy_lab.cpachecker.cfa.ast.c.CFieldReference;
import org.sosy_lab.cpachecker.cfa.ast.c.CFunctionCall;
import org.sosy_lab.cpachecker.cfa.ast.c.CFunctionCallAssignmentStatement;
import org.sosy_lab.cpachecker.cfa.ast.c.CFunctionCallExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CFunctionDeclaration;
import org.sosy_lab.cpachecker.cfa.ast.c.CIdExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CInitializer;
import org.sosy_lab.cpachecker.cfa.ast.c.CInitializerExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CInitializerList;
import org.sosy_lab.cpachecker.cfa.ast.c.CIntegerLiteralExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CPointerExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CStatement;
import org.sosy_lab.cpachecker.cfa.ast.c.CStringLiteralExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CTypeIdExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CUnaryExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CVariableDeclaration;
import org.sosy_lab.cpachecker.cfa.model.BlankEdge;
import org.sosy_lab.cpachecker.cfa.model.CFAEdge;
import org.sosy_lab.cpachecker.cfa.model.FunctionExitNode;
import org.sosy_lab.cpachecker.cfa.model.c.CAssumeEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CDeclarationEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionCallEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionEntryNode;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionReturnEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionSummaryEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionSummaryStatementEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CReturnStatementEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CStatementEdge;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.cfa.types.c.CBasicType;
import org.sosy_lab.cpachecker.cfa.types.c.CCompositeType;
import org.sosy_lab.cpachecker.cfa.types.c.CNumericTypes;
import org.sosy_lab.cpachecker.cfa.types.c.CPointerType;
import org.sosy_lab.cpachecker.cfa.types.c.CSimpleType;
import org.sosy_lab.cpachecker.cfa.types.c.CStorageClass;
import org.sosy_lab.cpachecker.cfa.types.c.CType;
import org.sosy_lab.cpachecker.core.interfaces.AbstractState;
import org.sosy_lab.cpachecker.core.interfaces.Precision;
import org.sosy_lab.cpachecker.core.interfaces.TransferRelation;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Access;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Allocation;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Order;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicHistory.Read;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicMemoryModel.UnsupportedMemory;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadExecution.EvaluationGroup;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Address;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Allocate;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Assign;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Assume;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Atom;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Binary;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Cast;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.CheckCall;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.CheckDeclaration;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Declare;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.EnterCall;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.External;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Fail;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.FinishLock;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Initialize;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Join;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.LeaveCall;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Load;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Lock;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Offset;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.PointerArithmetic;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Simple;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Spawn;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Store;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadInstruction.Unary;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Kind;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Pending;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadModularState.Resolved;
import org.sosy_lab.cpachecker.cpa.symbolicthread.SymbolicThreadState.Value;
import org.sosy_lab.cpachecker.exceptions.CPATransferException;
import org.sosy_lab.cpachecker.util.CFAUtils;
import org.sosy_lab.cpachecker.util.predicates.pathformula.pointeraliasing.BnBEventHeap;
import org.sosy_lab.cpachecker.util.predicates.smt.BitvectorFormulaManagerView;
import org.sosy_lab.cpachecker.util.predicates.smt.BooleanFormulaManagerView;
import org.sosy_lab.cpachecker.util.predicates.smt.Solver;
import org.sosy_lab.java_smt.api.BitvectorFormula;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.SolverException;

/** Local CFA transfers and an append-only pool of exact, immutable effects. */
final class SymbolicThreadTransfer implements TransferRelation, AutoCloseable {
  record Effect(String event, SymbolicHistory history) {}

  // Legacy standalone evaluator only. The thread-modular path uses lowered instructions.
  private static final class LegacyNeedEffect extends Exception {
    final String key;
    final SymbolicHistory prefix;

    LegacyNeedEffect(String pKey, SymbolicHistory pPrefix) {
      key = pKey;
      prefix = pPrefix;
    }
  }

  /** A suspended edge and choice prefix; each available effect is delivered at most once. */
  private static final class EffectRequest {
    final SymbolicThreadState source;
    final CFAEdge edge;
    final List<Effect> choices;
    final String key;
    final Set<Effect> seen = new LinkedHashSet<>();
    final List<Effect> local = new ArrayList<>();
    int cursor;

    EffectRequest(
        SymbolicThreadState pSource, CFAEdge pEdge, List<Effect> pChoices, LegacyNeedEffect need) {
      source = pSource;
      edge = pEdge;
      choices = ImmutableList.copyOf(pChoices);
      key = need.key;
      for (var access : need.prefix.writes().values()) {
        if (access.location().equals(key)) {
          local.add(new Effect(access.event(), need.prefix));
        }
      }
    }
  }

  private static final class Infeasible extends Exception {}

  private static final class Unsupported extends Exception {
    Unsupported(String message) {
      super(message);
    }
  }

  private final CFA cfa;
  private final MachineModel machine;
  private final @Nullable SymbolicMemoryModel memory;
  private final @Nullable BnBEventHeap heap;

  private record HeapCell(String region, BitvectorFormula address) {}

  private final Map<String, HeapCell> heapCells = new LinkedHashMap<>();
  private long memoryRecoveries;
  private final ShutdownNotifier shutdown;
  private final BitvectorFormulaManagerView bv;
  private final BooleanFormulaManagerView bool;
  private final int maxSteps;
  private final int maxEvents;
  private final int maxThreads;
  private final int maxStates;
  private final boolean reuseEffects;
  private final boolean combineAlternatives;
  private final boolean threadModularEffects;
  private final List<SymbolicThreadModularState> modularOutput = new ArrayList<>();
  private final Set<SymbolicThreadModularState.Publication> modularPublished =
      new LinkedHashSet<>();
  private long pendingStates;
  private long modularResumptions;
  private long localReadResumptions;
  private long instructionSteps;
  private final IdentityHashMap<CFAEdge, List<SymbolicThreadInstruction>> programs =
      new IdentityHashMap<>();

  boolean threadModularEffects() {
    return threadModularEffects;
  }

  private final org.sosy_lab.cpachecker.util.predicates.smt.FormulaManagerView fmgr;
  private final List<Context> completed = new ArrayList<>();
  private long alternativesCombined;
  private long combinedBatches;
  private final Map<String, List<Effect>> effectSequence = new LinkedHashMap<>();
  private final Map<String, Set<EffectRequest>> subscribers = new LinkedHashMap<>();
  private final Map<SymbolicThreadState, Set<EffectRequest>> dirtyRequests = new LinkedHashMap<>();
  private final Map<SymbolicThreadState, Set<CFAEdge>> startedEdges = new LinkedHashMap<>();
  private long deliveries;
  private final IdentityHashMap<CFAEdge, Integer> edgeIds = new IdentityHashMap<>();
  private final Map<String, Set<Effect>> effects = new LinkedHashMap<>();
  private final Set<String> mutexDeclarations = new LinkedHashSet<>();
  private final Set<String> definedGlobals = new LinkedHashSet<>();
  private final SymbolicHistorySolver checker;
  private final SymbolicStatePruning pruning;
  private final @Nullable SymbolicPredicateDomain predicateDomain;
  private long abstractTargets;
  private long pathRecoveries, recoveredFragments, spuriousPaths, recoveredBugs, pathRecoveryNanos;
  private int requestedSites;
  private final Set<SymbolicThreadState> waiting = new LinkedHashSet<>();
  private final Set<SymbolicThreadState> states = new LinkedHashSet<>();
  private final Set<String> incomplete = new LinkedHashSet<>();
  private List<String> witness = List.of();
  private long effectCount;
  private long imports;
  private int rounds;
  private boolean stateLimitReached;

  long effectVersion() {
    return effectCount;
  }

  void beginRound() {
    rounds++;
  }

  boolean hasWitness() {
    return !witness.isEmpty();
  }

  boolean exhaustedStates() {
    return stateLimitReached;
  }

  Set<String> incompleteReasons() {
    return ImmutableSet.copyOf(incomplete);
  }

  List<SymbolicThreadState> consumers() {
    return ImmutableList.copyOf(reuseEffects ? dirtyRequests.keySet() : waiting);
  }

  @Nullable SymbolicStateReuse reuse;
  private final List<String> passes = new ArrayList<>();

  boolean pendingRefinement() {
    return !hasWitness() && requestedSites > 0;
  }

  void recordPass(int reached, long nanos, long abstractLocks, String merges) {
    passes.add(
        "Symbolic CEGAR pass: round="
            + passes.size()
            + " tracked="
            + SymbolicPathPrecision.size()
            + " requested="
            + requestedSites
            + " predicates="
            + predicateDomain.requestedPredicates()
            + " assertion_paths="
            + pathRecoveries
            + " memory_paths="
            + memoryRecoveries
            + " rejected="
            + spuriousPaths
            + " reached="
            + reached
            + " abstract_locks="
            + abstractLocks
            + " analysis_seconds="
            + (nanos / 1e9)
            + merges
            + predicateDomain.catalogue.passStatistics()
            + (predicateDomain.constraints.enabled()
                ? " rules="
                    + predicateDomain.constraints.snapshot().size()
                    + " new_rules="
                    + predicateDomain.constraints.pendingCount()
                : "")
            + (reuse == null ? "" : reuse.statistics()));
  }

  /** Only the modular scheduler uses CEGAR. Keep compiled edges and exact solver caches. */
  void restart() {
    startedEdges.clear();
    modularOutput.clear();
    modularPublished.clear();
    states.clear();
    incomplete.clear();
    stateLimitReached = false;
    witness = List.of();
    requestedSites = 0;
    memoryRecoveries = abstractTargets = pathRecoveries = recoveredFragments = 0;
    spuriousPaths = recoveredBugs = pathRecoveryNanos = 0;
    pendingStates = modularResumptions = localReadResumptions = instructionSteps = 0;
    effectCount = imports = 0;
  }

  void printStatistics(PrintStream out) {
    passes.forEach(out::println);
    pruning.printStatistics(out);
    if (heap != null) {
      heap.printStatistics(out);
      out.println("BnB UF cells:                    " + heapCells.size());
      out.println("Memory error path recoveries:    " + memoryRecoveries);
    }
    if (predicateDomain != null) {
      predicateDomain.printStatistics(out);
    }
    out.println("Abstract target candidates:      " + abstractTargets);
    out.println("Error path recoveries:           " + pathRecoveries);
    out.println("Error path fragments recovered:  " + recoveredFragments);
    out.println("Spurious error paths:            " + spuriousPaths);
    out.println("Recovered concrete bugs:         " + recoveredBugs);
    out.println("Tracked CFA sites:               " + SymbolicPathPrecision.size());
    out.println("Requested additional sites:      " + requestedSites);
    out.printf(
        java.util.Locale.ROOT,
        "Error path recovery time:         %.6fs%n",
        pathRecoveryNanos / 1e9);
    out.println("Distinct local states:            " + states.size());
    if (Boolean.getBoolean("symbolic.profile")) {
      Set<Object> zeroPrecisionKeys = new LinkedHashSet<>();
      Set<Object> withoutData = new LinkedHashSet<>();
      Set<Object> withoutDataOrSources = new LinkedHashSet<>();
      Set<Object> withoutHistory = new LinkedHashSet<>();
      Set<Object> withoutDataControl = new LinkedHashSet<>();
      Set<Object> withoutDataControlRf = new LinkedHashSet<>();
      long totalData = 0, totalEvents = 0, totalReads = 0;
      for (var s : states) {
        var h = s.history();
        Map<String, CType> localTypes = new java.util.TreeMap<>();
        s.locals().forEach((name, value) -> localTypes.put(name, value.type()));
        Set<String> pendingLocations = new java.util.TreeSet<>();
        s.pendingWrites()
            .forEach(
                id -> {
                  if (h.writes().containsKey(id)) {
                    pendingLocations.add(h.writes().get(id).location());
                  }
                });
        // Diagnostic potential only: these keys are NOT used for coverage or transfer.
        zeroPrecisionKeys.add(
            List.of(
                s.actor(),
                s.node(),
                localTypes,
                s.stack(),
                s.handles(),
                s.heldLocks(),
                s.atomicStack().size(),
                pendingLocations,
                s.returned() == null ? "" : s.returned().type(),
                s.target(),
                s.exited()));
        var hNoData = new SymbolicHistory.Builder(h);
        hNoData.data.clear();
        var local = s.withHistory(SymbolicHistory.empty());
        withoutData.add(s.withHistory(hNoData.build()));
        withoutDataOrSources.add(List.of(local, h.skeleton()));
        withoutHistory.add(local);
        totalData += h.data().size();
        totalEvents += h.events().size();
        totalReads += h.reads().size();
        var noControl = new SymbolicHistory.Builder(hNoData.build());
        noControl.steps.reset(Map.of());
        Map<String, SymbolicHistory.Event> canonical = new LinkedHashMap<>();
        h.events()
            .forEach(
                (id, event) -> canonical.put(id, new SymbolicHistory.Event(id, event.actor(), "")));
        noControl.events.reset(canonical);
        withoutDataControl.add(s.withHistory(noControl.build()));
        noControl.reads.reset(Map.of());
        withoutDataControlRf.add(s.withHistory(noControl.build()));
      }
      out.println("Census zero-precision value/control keys: " + zeroPrecisionKeys.size());
      out.println("Census keys without data:        " + withoutData.size());
      out.println("Census keys without data or rf:  " + withoutDataOrSources.size());
      out.println("Census keys without history:     " + withoutHistory.size());
      out.println("Census keys without data/control: " + withoutDataControl.size());
      out.println("Census keys without data/control/rf: " + withoutDataControlRf.size());
      out.println("Census stored data clauses:      " + totalData);
      out.println("Census stored events:            " + totalEvents);
      out.println("Census stored read bindings:     " + totalReads);
    }
    out.println("Published effects:                " + effectCount);
    out.println("Effect fixed-point rounds:        " + rounds);
    out.println("Effect composition attempts:      " + imports);
    out.println("SMT feasibility checks:           " + checker.checks());
    out.println("SMT cache hits:                   " + checker.cacheHits());
    out.println("UNSAT histories:                  " + checker.rejected());
    out.println("New effect deliveries:           " + deliveries);
    out.println("Alternatives combined:           " + alternativesCombined);
    out.println("Combined successor batches:      " + combinedBatches);
    out.println("Pending access states emitted:   " + pendingStates);
    out.println("Applied effect resumptions:      " + modularResumptions);
    out.println("Local read resumptions:          " + localReadResumptions);
    out.println("Instruction transfers:          " + instructionSteps);
    checker.printStatistics(out);
    out.println("Incomplete reasons:               " + incomplete);
    if (!witness.isEmpty()) {
      out.println("Concurrent execution from SMT model:");
      witness.forEach(line -> out.println("  " + line));
    }
  }

  SymbolicThreadTransfer(
      CFA pCfa,
      Solver solver,
      ShutdownNotifier pShutdown,
      int pMaxSteps,
      int pMaxEvents,
      int pMaxThreads,
      int pMaxStates,
      SymbolicHistorySolver pChecker,
      boolean pReuseEffects,
      boolean pCombineAlternatives,
      boolean pThreadModularEffects,
      @Nullable SymbolicPredicateDomain pPredicateDomain,
      boolean sharedMemory,
      @Nullable BnBEventHeap pHeap) {
    heap = pHeap;
    predicateDomain = pPredicateDomain;
    threadModularEffects = pThreadModularEffects;
    combineAlternatives = pCombineAlternatives;
    fmgr = solver.getFormulaManager();
    pruning = new SymbolicStatePruning(fmgr);
    cfa = pCfa;
    machine = cfa.getMachineModel();
    memory = sharedMemory ? new SymbolicMemoryModel(machine) : null;
    shutdown = pShutdown;
    bv = solver.getFormulaManager().getBitvectorFormulaManager();
    bool = solver.getFormulaManager().getBooleanFormulaManager();
    checker = pChecker;
    maxSteps = pMaxSteps;
    maxEvents = pMaxEvents;
    maxThreads = pMaxThreads;
    maxStates = pMaxStates;
    reuseEffects = pReuseEffects && !threadModularEffects;
    for (var node : cfa.nodes()) {
      for (var edge : CFAUtils.leavingEdges(node)) {
        edgeIds.put(edge, edgeIds.size());
        if (edge instanceof CDeclarationEdge declaration
            && declaration.getDeclaration() instanceof CVariableDeclaration variable
            && variable.isGlobal()
            && variable.getCStorageClass() != CStorageClass.EXTERN) {
          definedGlobals.add(variable.getQualifiedName());
          if (memory != null) {
            memory.register(variable.getQualifiedName(), variable.getType(), false);
          }
        }
        if (edge instanceof CStatementEdge statement
            && statement.getStatement() instanceof CFunctionCall call) {
          var expression = call.getFunctionCallExpression();
          if (memory != null && functionName(expression).equals("malloc")) {
            try {
              memory.register(
                  "heap:" + edgeIds.get(edge),
                  memory.allocationType(
                      expression,
                      call instanceof CFunctionCallAssignmentStatement assignment
                          ? assignment.getLeftHandSide().getExpressionType()
                          : null),
                  true);
            } catch (UnsupportedMemory unsupported) {
              // Diagnose only if execution reaches this allocation.
            }
          }
          if (functionName(expression).startsWith("pthread_mutex_")
              && !expression.getParameterExpressions().isEmpty()) {
            CExpression address = expression.getParameterExpressions().get(0);
            if (address instanceof CUnaryExpression unary
                && unary.getOperator() == CUnaryExpression.UnaryOperator.AMPER
                && unary.getOperand() instanceof CIdExpression id) {
              mutexDeclarations.add(id.getDeclaration().getQualifiedName());
            }
          }
        }
      }
    }
    if (heap != null) {
      for (var object : memory.objects()) {
        if (mutexDeclarations.contains(object.name())) {
          continue;
        }
        try {
          for (var cell : memory.cells(object)) {
            String region =
                cell.owner() == null
                    ? heap.region(cell.type())
                    : heap.region(cell.owner(), cell.type(), cell.field());
            heapCells.put(
                cell.location(),
                new HeapCell(
                    "bnb:" + width(cell.type()) + ":" + region,
                    bv.makeBitvector(
                        machine.getSizeofPtr() * machine.getSizeofCharInBits(), cell.address())));
          }
        } catch (UnsupportedMemory | Unsupported unsupported) {
          // The declaration or allocation reports unsupported layouts if reached.
        }
      }
    }
  }

  @Override
  public Collection<? extends AbstractState> getAbstractSuccessors(
      AbstractState abstractState, Precision precision)
      throws CPATransferException, InterruptedException {
    if (abstractState instanceof SymbolicThreadModularState modular) {
      return modularSuccessors(modular, precision);
    }
    SymbolicThreadState state = (SymbolicThreadState) abstractState;
    if (state.target() || state.exited() || stateLimitReached) {
      return List.of();
    }
    if (state.node() instanceof FunctionExitNode && state.stack().isEmpty()) {
      if (!state.atomicStack().isEmpty()) {
        incomplete.add("thread exits inside an atomic section");
      } else if (threadModularEffects) {
        var publication =
            new SymbolicThreadModularState.Publication(
                "exit:" + state.actor(), new Effect(state.last(), state.history()));
        if (modularPublished.add(publication)) {
          effectCount++;
        }
        modularOutput.add(SymbolicThreadModularState.emit(state, List.of(publication), null));
      } else {
        publish("exit:" + state.actor(), new Effect(state.last(), state.history()));
      }
      return List.of();
    }
    if (state.step() >= maxSteps) {
      incomplete.add("local step bound " + maxSteps);
      return List.of();
    }
    Set<SymbolicThreadState> result = new LinkedHashSet<>();
    resumePending(state, null, result);
    for (var edge : CFAUtils.leavingEdges(state.node())) {
      if (reuseEffects
          && !startedEdges.computeIfAbsent(state, unused -> new LinkedHashSet<>()).add(edge)) {
        continue;
      }
      if (edge instanceof CFunctionSummaryStatementEdge) {
        continue; // ordinary calls use their call and return edges
      }
      if (edge instanceof CDeclarationEdge declaration
          && !(declaration.getDeclaration() instanceof CVariableDeclaration)) {
        // Header declarations have no execution event and should not consume an unfolding bound.
        var next =
            new SymbolicThreadState(
                state.actor(),
                edge.getSuccessor(),
                state.step(),
                state.locals(),
                state.stack(),
                state.handles(),
                state.heldLocks(),
                state.atomicStack(),
                state.pendingWrites(),
                state.last(),
                state.history(),
                state.returned(),
                false,
                false);
        if (register(next)) {
          result.add(next);
        }
        continue;
      }
      if (edge instanceof CFunctionReturnEdge ret
          && (state.stack().isEmpty()
              || state.stack().get(state.stack().size() - 1) != ret.getSummaryEdge())) {
        continue;
      }
      expand(state, edge, List.of(), result);
    }
    flushCompleted(result);
    return result;
  }

  @Override
  public Collection<? extends AbstractState> getAbstractSuccessorsForEdge(
      AbstractState state, Precision precision, CFAEdge edge)
      throws CPATransferException, InterruptedException {
    Set<SymbolicThreadState> result = new LinkedHashSet<>();
    var source = (SymbolicThreadState) state;
    resumePending(source, edge, result);
    if (!reuseEffects
        || startedEdges.computeIfAbsent(source, unused -> new LinkedHashSet<>()).add(edge)) {
      expand(source, edge, List.of(), result);
    }
    flushCompleted(result);
    return result;
  }

  private void resumePending(
      SymbolicThreadState source, @Nullable CFAEdge edge, Set<SymbolicThreadState> result)
      throws CPATransferException, InterruptedException {
    var pending = dirtyRequests.get(source);
    if (pending == null) {
      return;
    }
    // Remove the current batch before processing: newly published effects can dirty it again.
    var batch = ImmutableList.copyOf(pending);
    for (var request : batch) {
      if (edge == null || request.edge == edge) {
        pending.remove(request);
      }
    }
    if (pending.isEmpty()) {
      dirtyRequests.remove(source);
    }
    for (var request : batch) {
      if (edge == null || request.edge == edge) {
        resume(request, result);
      }
    }
  }

  private void resume(EffectRequest request, Set<SymbolicThreadState> result)
      throws CPATransferException, InterruptedException {
    List<Effect> available = effectSequence.getOrDefault(request.key, List.of());
    int end = available.size();
    // Preserve the original global-before-local candidate order; don't iterate a live pool.
    List<Effect> candidates = new ArrayList<>(available.subList(request.cursor, end));
    request.cursor = end;
    candidates.addAll(request.local);
    request.local.clear();
    for (var candidate : candidates) {
      if (request.seen.add(candidate)) {
        deliveries++;
        List<Effect> selected = new ArrayList<>(request.choices);
        selected.add(candidate);
        expand(request.source, request.edge, selected, result);
      }
    }
  }

  private void expand(
      SymbolicThreadState source,
      CFAEdge edge,
      List<Effect> choices,
      Set<SymbolicThreadState> result)
      throws CPATransferException, InterruptedException {
    shutdown.shutdownIfNecessary();
    if (stateLimitReached) {
      return;
    }
    if (threadModularEffects) {
      startInstructions(source, edge);
      return;
    }
    try {
      Context context = new Context(source, edge, choices);
      context.executeLegacy();
      if (combineAlternatives) {
        completed.add(context);
      } else {
        finish(context, context.freeze(), result);
      }
    } catch (LegacyNeedEffect need) {
      if (reuseEffects) {
        var request = new EffectRequest(source, edge, choices, need);
        subscribers.computeIfAbsent(need.key, unused -> new LinkedHashSet<>()).add(request);
        resume(request, result);
        return;
      }
      waiting.add(source);
      Set<Effect> candidates = new LinkedHashSet<>(effects.getOrDefault(need.key, Set.of()));
      for (var access : need.prefix.writes().values()) {
        if (access.location().equals(need.key)) {
          candidates.add(new Effect(access.event(), need.prefix));
        }
      }
      for (var candidate : candidates) {
        List<Effect> selected = new ArrayList<>(choices);
        selected.add(candidate);
        expand(source, edge, selected, result);
      }
    } catch (Infeasible infeasible) {
      // Conflicting source occurrences/branches are exact incompatibilities.
    } catch (Unsupported unsupported) {
      incomplete.add(unsupported.getMessage() + " at " + edge.getFileLocation());
    } catch (SolverException failure) {
      throw new CPATransferException("Symbolic effect feasibility failed", failure);
    }
  }

  private void finish(Context context, SymbolicThreadState next, Set<SymbolicThreadState> result)
      throws SolverException, InterruptedException {
    if (!withinBounds(next.history())
        || !checker.feasible(next.history(), context.source.history())) {
      return;
    }
    if (next.target() && !checker.validateTarget(next.history())) {
      return;
    }
    if (next.target() && SymbolicStatePruning.enabled()) {
      abstractTargets++;
      long start = System.nanoTime();
      pathRecoveries++;
      var candidate = SymbolicPathTrace.validate(next.history().trace(), checker);
      var recovered = candidate.recovery();
      recoveredFragments += recovered.fragments();
      boolean concrete = candidate.validated();
      pathRecoveryNanos += System.nanoTime() - start;
      if (concrete) {
        recoveredBugs++;
        next = next.withHistory(recovered.history());
      } else {
        requestRefinement(recovered, next.history());
        return;
      }
    }
    if (!next.target()) {
      if (predicateDomain == null) {
        next = pruning.project(next);
      } else if (!threadModularEffects) {
        // The legacy scheduler publishes inside transfer. Thread-modular publications are
        // abstracted together with their owner by the CPA precision-adjustment operator.
        next = predicateDomain.project(next);
      }
    }
    if (!register(next)) {
      return;
    }
    if (threadModularEffects) {
      finishModular(context, next);
      return;
    }
    result.add(next);
    if (next.target()) {
      witness = checker.witness(next.history());
      return;
    }
    if (next.atomicStack().isEmpty()) {
      for (String write : context.toPublish) {
        publish(next.history().writes().get(write).location(), new Effect(write, next.history()));
      }
    }
    for (String begin : context.completedAtomics) {
      publish(
          "atomic:" + begin, new Effect(next.history().atomicEnds().get(begin), next.history()));
    }
    if (next.exited()) {
      if (!next.atomicStack().isEmpty()) {
        incomplete.add("pthread_exit inside an atomic section");
      } else {
        publish("exit:" + next.actor(), new Effect(next.last(), next.history()));
      }
    }
    if (context.child != null) {
      var child = context.child;
      if (withinBounds(child.history()) && register(child)) {
        result.add(child);
      }
    }
  }

  /** Merge only within one transfer batch; later effects create separate incremental batches. */
  private void flushCompleted(Set<SymbolicThreadState> result)
      throws CPATransferException, InterruptedException {
    if (completed.isEmpty()) {
      return;
    }
    Map<Object, List<Context>> groups = new LinkedHashMap<>();
    for (var context : completed) {
      var state = context.freeze();
      Object key =
          context.child != null
              ? context
              : List.of(
                  state.withHistory(SymbolicHistory.empty()),
                  state.history().skeleton(),
                  context.toPublish,
                  context.completedAtomics);
      groups.computeIfAbsent(key, unused -> new ArrayList<>()).add(context);
    }
    completed.clear();
    try {
      for (var group : groups.values()) {
        shutdown.shutdownIfNecessary();
        var context = group.get(0);
        var state = context.freeze();
        var histories = group.stream().map(c -> c.history.build()).distinct().toList();
        if (histories.size() > 1) {
          state = state.withHistory(SymbolicHistory.combine(histories, fmgr));
          alternativesCombined += histories.size() - 1;
          combinedBatches++;
        }
        finish(context, state, result);
        if (hasWitness() || stateLimitReached) {
          break;
        }
      }
    } catch (SolverException failure) {
      throw new CPATransferException("Combined effect feasibility failed", failure);
    }
  }

  private void finishModular(Context context, SymbolicThreadState next)
      throws SolverException, InterruptedException {
    if (next.target()) {
      witness = checker.witness(next.history());
      modularOutput.add(SymbolicThreadModularState.run(next));
      return;
    }
    List<SymbolicThreadModularState.Publication> publications = new ArrayList<>();
    if (next.atomicStack().isEmpty()) {
      for (String write : context.toPublish) {
        publications.add(
            new SymbolicThreadModularState.Publication(
                next.history().writes().get(write).location(), new Effect(write, next.history())));
      }
    }
    for (String begin : context.completedAtomics) {
      publications.add(
          new SymbolicThreadModularState.Publication(
              "atomic:" + begin,
              new Effect(next.history().atomicEnds().get(begin), next.history())));
    }
    if (next.exited()) {
      if (!next.atomicStack().isEmpty()) {
        incomplete.add("pthread_exit inside an atomic section");
      } else {
        publications.add(
            new SymbolicThreadModularState.Publication(
                "exit:" + next.actor(), new Effect(next.last(), next.history())));
      }
    }
    var child = context.child;
    if (child != null && (!withinBounds(child.history()) || !register(child))) {
      child = null;
    }
    if (!publications.isEmpty()) {
      for (var publication : publications) {
        if (modularPublished.add(publication)) {
          effectCount++;
        }
      }
      modularOutput.add(SymbolicThreadModularState.emit(next, publications, child));
    } else {
      modularOutput.add(SymbolicThreadModularState.run(next));
      if (child != null) {
        modularOutput.add(SymbolicThreadModularState.run(child));
      }
    }
  }

  /** No pool lookup here: pending states are paired with projections by ThreadModularCPA. */
  private Collection<SymbolicThreadModularState> modularSuccessors(
      SymbolicThreadModularState state, Precision precision)
      throws CPATransferException, InterruptedException {
    shutdown.shutdownIfNecessary();
    modularOutput.clear();
    if (stateLimitReached) {
      return List.of();
    }
    switch (state.kind()) {
      case RUN -> {
        for (var next : getAbstractSuccessors(state.local(), precision)) {
          modularOutput.add(SymbolicThreadModularState.run((SymbolicThreadState) next));
        }
      }
      case INSTRUCTION -> {
        var cached = reuse == null ? null : reuse.lookup(state.execution());
        if (cached == null) {
          executeInstruction(state.execution());
        } else {
          modularOutput.add(cached);
        }
      }
      case PENDING -> {
        List<Resolved> sources = new ArrayList<>();
        for (var effect : localSources(state.pending())) {
          var history = SymbolicThreadApplyOperator.compatible(state.pending(), effect, fmgr);
          if (history != null) {
            sources.add(new Resolved(effect, history));
          }
        }
        localReadResumptions += sources.size();
        resolveInstruction(state.pending(), sources);
      }
      case EMIT -> {
        boolean terminal =
            state.local().exited()
                || (state.local().node() instanceof FunctionExitNode
                    && state.local().stack().isEmpty());
        modularOutput.add(terminal ? state.done() : SymbolicThreadModularState.run(state.local()));
        if (state.child() != null) {
          modularOutput.add(SymbolicThreadModularState.run(state.child()));
        }
      }
      case APPLIED -> {
        modularResumptions += state.resolved().size();
        resolveInstruction(state.pending(), state.resolved());
      }
      case PROJECTION, DONE -> {}
    }
    return List.copyOf(modularOutput);
  }

  static List<Effect> localSources(Pending pending) {
    if (pending.read() == null) {
      return List.of();
    }
    return pending.prefix().writes().values().stream()
        .filter(write -> write.location().equals(pending.key()))
        .map(write -> new Effect(write.event(), pending.prefix()))
        .toList();
  }

  private List<SymbolicThreadInstruction> program(CFAEdge edge) {
    var existing = programs.get(edge);
    if (existing != null) {
      return existing;
    }
    List<SymbolicThreadInstruction> code = new ArrayList<>();
    code.add(Simple.INHERITED_ATOMICS);
    try {
      lowerEdge(edge, code);
    } catch (Unsupported | UnsupportedMemory unsupported) {
      code.clear();
      code.add(Simple.INHERITED_ATOMICS);
      code.add(new Fail(unsupported.getMessage()));
    }
    code.add(Simple.FINISH);
    var result = List.copyOf(code);
    programs.put(edge, result);
    return result;
  }

  private void lowerEdge(CFAEdge edge, List<SymbolicThreadInstruction> code)
      throws Unsupported, UnsupportedMemory {
    if (edge instanceof CAssumeEdge assume) {
      lowerExpression(assume.getExpression(), code);
      code.add(new Assume(assume.getTruthAssumption()));
    } else if (edge instanceof CDeclarationEdge declaration
        && declaration.getDeclaration() instanceof CVariableDeclaration variable) {
      if (memory != null
          && variable.isGlobal()
          && variable.getCStorageClass() != CStorageClass.EXTERN
          && !mutexDeclarations.contains(variable.getQualifiedName())
          && variable.getType().getCanonicalType() instanceof CCompositeType) {
        for (var init :
            memory.initializers(
                memory.object(variable.getQualifiedName()), variable.getInitializer())) {
          if (init.expression() != null) {
            lowerExpression(init.expression(), code);
          }
          code.add(
              new Initialize(
                  init.cell().location(), init.cell().type(), init.expression() != null));
        }
      } else if (variable.getCStorageClass() != CStorageClass.EXTERN
          && !mutexDeclarations.contains(variable.getQualifiedName())
          && variable.getInitializer() instanceof CInitializerExpression initializer) {
        code.add(new CheckDeclaration(variable));
        lowerExpression(initializer.getExpression(), code);
        code.add(new Declare(variable, true));
      } else {
        code.add(new Declare(variable, false));
      }
    } else if (edge instanceof CFunctionCallEdge call) {
      if (isError(functionName(call.getFunctionCallExpression()))) {
        code.add(Simple.TARGET);
      } else {
        code.add(new CheckCall(call));
        boolean unordered =
            call.getArguments().stream().filter(arg -> sharedReads(arg) > 0).count() > 1;
        if (unordered && heap == null) {
          throw new Unsupported("multiple unsequenced shared reads in call arguments");
        }
        if (unordered) {
          code.add(Simple.BEGIN_UNSEQUENCED);
        }
        for (int i = 0; i < call.getArguments().size(); i++) {
          if (unordered && i > 0) {
            code.add(Simple.NEXT_OPERAND);
          }
          lowerExpression(call.getArguments().get(i), code);
        }
        if (unordered) {
          code.add(Simple.END_UNSEQUENCED);
        }
        code.add(new EnterCall(call));
      }
    } else if (edge instanceof CFunctionReturnEdge ret) {
      if (memory != null
          && ret.getFunctionCall() instanceof CFunctionCallAssignmentStatement assignment
          && addressReads(assignment.getLeftHandSide()) > 0) {
        throw new Unsupported("unsequenced shared destination address and function call");
      }
      code.add(new LeaveCall(ret));
      if (ret.getFunctionCall() instanceof CFunctionCallAssignmentStatement assignment) {
        lowerAssignment(assignment.getLeftHandSide(), code);
      }
      code.add(Simple.CLEAR_RETURN);
    } else if (edge instanceof CReturnStatementEdge ret) {
      if (ret.getExpression().isPresent()) {
        lowerExpression(ret.getExpression().orElseThrow(), code);
        code.add(Simple.RETURN_VALUE);
      } else {
        code.add(Simple.RETURN_VOID);
      }
    } else if (edge instanceof CStatementEdge statement) {
      var stmt = statement.getStatement();
      if (stmt instanceof CFunctionCall call) {
        var expression = call.getFunctionCallExpression();
        String name = functionName(expression);
        boolean freshValue =
            name.startsWith("__VERIFIER_nondet_") && expression.getParameterExpressions().isEmpty();
        if (memory != null
            && stmt instanceof CFunctionCallAssignmentStatement assignment
            && addressReads(assignment.getLeftHandSide()) > 0
            && !freshValue) {
          throw new Unsupported("unsequenced shared destination address and function call");
        }
        if (name.equals("__VERIFIER_assume")) {
          lowerExpression(expression.getParameterExpressions().get(0), code);
          code.add(new Assume(true));
          code.add(Simple.ZERO);
        } else if (name.equals("pthread_join")) {
          code.add(new Join(expression));
        } else if (name.equals("pthread_mutex_lock")) {
          code.add(new Lock(expression));
          code.add(new FinishLock(expression));
        } else if (heap != null
            && name.equals("pthread_create")
            && expression.getParameterExpressions().size() == 4) {
          // A shared argument must finish its normal reads-from protocol before the spawn.
          lowerExpression(expression.getParameterExpressions().get(3), code);
          code.add(new Spawn(expression));
        } else if (memory != null && name.equals("malloc")) {
          code.add(new Allocate(expression));
        } else {
          code.add(new External(expression));
        }
        if (stmt instanceof CFunctionCallAssignmentStatement assignment) {
          lowerAssignment(assignment.getLeftHandSide(), code);
        } else {
          code.add(Simple.DISCARD);
        }
      } else if (stmt instanceof CAssignment assignment
          && assignment.getRightHandSide() instanceof CExpression expression) {
        if (memory != null
            && addressReads(assignment.getLeftHandSide()) > 0
            && sharedReads(expression) > 0) {
          throw new Unsupported("unsequenced shared reads in assignment address and value");
        }
        lowerExpression(expression, code);
        lowerAssignment(assignment.getLeftHandSide(), code);
      } else if (stmt instanceof CExpressionStatement expression) {
        lowerExpression(expression.getExpression(), code);
        code.add(Simple.DISCARD);
      } else {
        throw new Unsupported("unsupported statement " + stmt.toASTString());
      }
    } else if (!(edge instanceof BlankEdge)) {
      throw new Unsupported("unsupported CFA edge " + edge.getEdgeType());
    }
  }

  private void lowerExpression(CExpression expression, List<SymbolicThreadInstruction> code)
      throws Unsupported, UnsupportedMemory {
    if (memory != null
        && expression instanceof CUnaryExpression address
        && address.getOperator() == CUnaryExpression.UnaryOperator.AMPER) {
      if (address.getOperand() instanceof CIdExpression id
          && id.getDeclaration() instanceof CFunctionDeclaration) {
        code.add(new Atom(expression));
      } else {
        lowerAddress(address.getOperand(), code);
      }
    } else if (memory != null
        && (expression instanceof CPointerExpression || expression instanceof CFieldReference)) {
      lowerAddress(expression, code);
      code.add(new Load(expression.getExpressionType()));
    } else if (expression instanceof CCastExpression cast) {
      lowerExpression(cast.getOperand(), code);
      code.add(new Cast(cast.getExpressionType()));
    } else if (expression instanceof CUnaryExpression unary
        && unary.getOperator() != CUnaryExpression.UnaryOperator.SIZEOF) {
      lowerExpression(unary.getOperand(), code);
      code.add(new Unary(unary));
    } else if (expression instanceof CBinaryExpression binary) {
      boolean unordered =
          sharedReads(binary.getOperand1()) > 0 && sharedReads(binary.getOperand2()) > 0;
      if (unordered && heap == null) {
        throw new Unsupported("multiple unsequenced shared reads in one expression");
      }
      boolean pointerMath =
          heap != null
              && (binary.getOperator() == CBinaryExpression.BinaryOperator.PLUS
                  || binary.getOperator() == CBinaryExpression.BinaryOperator.MINUS)
              && (binary.getOperand1().getExpressionType().getCanonicalType()
                      instanceof CPointerType
                  || binary.getOperand2().getExpressionType().getCanonicalType()
                      instanceof CPointerType);
      if (!pointerMath
          && binary.getCalculationType().getCanonicalType() instanceof CPointerType
          && (memory == null
              || (binary.getOperator() != CBinaryExpression.BinaryOperator.EQUALS
                  && binary.getOperator() != CBinaryExpression.BinaryOperator.NOT_EQUALS))) {
        throw new Unsupported("pointer arithmetic/ordering");
      }
      if (unordered) {
        code.add(Simple.BEGIN_UNSEQUENCED);
      }
      lowerExpression(binary.getOperand1(), code);
      if (!pointerMath) {
        code.add(new Cast(binary.getCalculationType()));
      }
      if (unordered) {
        code.add(Simple.NEXT_OPERAND);
      }
      lowerExpression(binary.getOperand2(), code);
      if (!pointerMath) {
        code.add(new Cast(binary.getCalculationType()));
      }
      if (unordered) {
        code.add(Simple.END_UNSEQUENCED);
      }
      code.add(pointerMath ? new PointerArithmetic(binary) : new Binary(binary));
    } else {
      code.add(new Atom(expression));
    }
  }

  private void lowerAssignment(CExpression destination, List<SymbolicThreadInstruction> code)
      throws Unsupported, UnsupportedMemory {
    if (memory != null && !(destination instanceof CIdExpression)) {
      lowerAddress(destination, code);
      code.add(new Store(destination.getExpressionType()));
    } else {
      code.add(new Assign(destination));
    }
  }

  private void lowerAddress(CExpression expression, List<SymbolicThreadInstruction> code)
      throws Unsupported, UnsupportedMemory {
    if (expression instanceof CIdExpression id
        && id.getDeclaration() instanceof CVariableDeclaration variable
        && variable.isGlobal()
        && !mutexDeclarations.contains(variable.getQualifiedName())) {
      var object = memory.object(variable.getQualifiedName());
      code.add(new Address(object.name(), new CPointerType(false, false, id.getExpressionType())));
    } else if (expression instanceof CPointerExpression pointer) {
      lowerExpression(pointer.getOperand(), code);
    } else if (expression instanceof CFieldReference field) {
      CType owner = field.getFieldOwner().getExpressionType().getCanonicalType();
      if (field.isPointerDereference()) {
        lowerExpression(field.getFieldOwner(), code);
        owner = ((CPointerType) owner).getType();
      } else {
        lowerAddress(field.getFieldOwner(), code);
      }
      code.add(
          new Offset(
              memory.fieldOffset(owner, field.getFieldName()),
              new CPointerType(false, false, field.getExpressionType()),
              owner));
    } else {
      throw new Unsupported("address of unsupported/local object " + expression.toASTString());
    }
  }

  private void startInstructions(SymbolicThreadState source, CFAEdge edge) {
    program(edge);
    try {
      var context = new Context(source, edge, List.of());
      modularOutput.add(SymbolicThreadModularState.instruction(context.snapshot(0, List.of())));
    } catch (Infeasible infeasible) {
      // Conflicting CFA choice in an imported history.
    }
  }

  private static Value pop(List<Value> values) {
    return values.remove(values.size() - 1);
  }

  private void awaitInstruction(
      Context context, int pc, List<Value> values, String key, @Nullable Access read) {
    var execution = context.snapshot(pc, values);
    if (withinBounds(execution.current().history())) {
      pendingStates++;
      modularOutput.add(SymbolicThreadModularState.pending(new Pending(execution, key, read)));
    }
  }

  private void awaitRead(Context context, int pc, List<Value> values, String location, CType type)
      throws Unsupported {
    var cell = heapCells.get(location);
    awaitRead(
        context,
        pc,
        values,
        cell == null ? location : cell.region(),
        type,
        cell == null ? null : cell.address());
  }

  private void awaitRead(
      Context context,
      int pc,
      List<Value> values,
      String location,
      CType type,
      @Nullable BitvectorFormula address)
      throws Unsupported {
    String id = context.event("read " + location);
    Value value = fresh(type, id);
    values.add(value);
    awaitInstruction(
        context,
        pc,
        values,
        location,
        new Access(
            id, location, value.formula(), context.addressSlot(context.history, id, address)));
  }

  // No pointer validation, synchronization, publications, or registration of completed states.
  boolean localInstruction(SymbolicThreadExecution execution) {
    var op = program(execution.edge()).get(execution.pc());
    return (op instanceof Simple && op != Simple.FINISH)
        || op instanceof Atom
        || op instanceof Address
        || op instanceof Cast
        || op instanceof Unary
        || op instanceof Binary
        || op instanceof CheckDeclaration
        || op instanceof CheckCall
        || op instanceof LeaveCall;
  }

  boolean retainPrefixStep(
      SymbolicThreadModularState from, SymbolicThreadModularState to, SymbolicThreadPrecision old) {
    if (to.isTarget() || !to.disjuncts().isEmpty()) {
      return false;
    }
    if (from.kind() == Kind.RUN && from.local().node().getNumLeavingEdges() == 1) {
      var edge = from.local().node().getLeavingEdge(0);
      if (to.kind() == Kind.RUN
          && edge instanceof CDeclarationEdge declaration
          && !(declaration.getDeclaration() instanceof CVariableDeclaration)) {
        return register(to.local());
      }
      if (to.kind() == Kind.INSTRUCTION && to.execution().edge() == edge) {
        int site = edgeIds.get(edge);
        if (old.sites().contains(site) != SymbolicPathPrecision.site(site)) {
          return false;
        }
        SymbolicPathPrecision.step(from.local().actor() + "/" + from.local().step(), site);
        return true;
      }
    }
    if (from.kind() != Kind.INSTRUCTION) {
      return false;
    }
    var input = from.execution();
    var op = program(input.edge()).get(input.pc());
    if (to.kind() == Kind.INSTRUCTION && localInstruction(input)) {
      // A pending read converted to TOP by the adapter also looks like an instruction.
      return from.local().history().trace() == to.local().history().trace()
          && from.local().history().equals(to.local().history());
    }
    // A tracked BnB cut skips projection in both passes. Register its raw state for maxStates.
    return op == Simple.FINISH
        && heap != null
        && input.child() == null
        && to.kind() == Kind.RUN
        && SymbolicPathPrecision.site(edgeIds.get(input.edge()))
        && register(to.local());
  }

  private void executeInstruction(SymbolicThreadExecution execution)
      throws CPATransferException, InterruptedException {
    instructionSteps++;
    Context context = new Context(execution, execution.current().history());
    List<Value> values = new ArrayList<>(execution.values());
    int pc = execution.pc();
    var instruction = program(execution.edge()).get(pc);
    try {
      if (instruction == Simple.INHERITED_ATOMICS) {
        for (var section : context.history.atomicEnds.entrySet()) {
          if (section.getValue().isEmpty()
              && !context
                  .history
                  .events
                  .get(section.getKey())
                  .actor()
                  .equals(context.source.actor())) {
            awaitInstruction(context, pc, values, "atomic:" + section.getKey(), null);
            return;
          }
        }
      } else if (instruction == Simple.FINISH) {
        if (!values.isEmpty()) {
          throw new IllegalStateException("Unconsumed symbolic operands at edge boundary");
        }
        if (context.atomicStack.isEmpty()) {
          context.toPublish.addAll(context.pendingWrites);
          context.pendingWrites.clear();
        }
        finish(context, context.freeze(), new LinkedHashSet<>());
        return;
      } else if (instruction instanceof Atom atom) {
        if (atom.expression() instanceof CIdExpression id
            && id.getDeclaration() instanceof CVariableDeclaration variable
            && variable.isGlobal()) {
          String name = id.getDeclaration().getQualifiedName();
          context.checkIdentifier(id);
          if (!definedGlobals.contains(name)) {
            throw new Unsupported("undefined external global " + name);
          }
          awaitRead(context, pc, values, name, id.getExpressionType());
          return;
        }
        values.add(context.atom(atom.expression()));
      } else if (instruction instanceof Address address) {
        values.add(number(address.type(), memory.object(address.object()).base()));
      } else if (instruction instanceof Offset offset) {
        Value base = pop(values);
        checkFieldOwner(context, base, offset.owner());
        values.add(
            new Value(
                bv.add(base.formula(), number(base.type(), offset.bytes()).formula()),
                offset.type()));
      } else if (instruction instanceof Load load) {
        resolveMemory(context, execution, values, pop(values), load.type(), null);
        return;
      } else if (instruction instanceof Store store) {
        Value address = pop(values);
        Value value = pop(values);
        resolveMemory(context, execution, values, address, store.type(), value);
        return;
      } else if (instruction instanceof Initialize init) {
        Value value =
            init.explicit() ? cast(pop(values), init.type()) : number(init.type(), BigInteger.ZERO);
        context.write(init.location(), value);
      } else if (instruction instanceof Allocate allocate) {
        values.add(context.allocate(allocate.call()));
      } else if (instruction instanceof Cast cast) {
        values.add(cast(pop(values), cast.type()));
      } else if (instruction instanceof Unary unary) {
        values.add(context.unaryValue(unary.expression(), pop(values)));
      } else if (instruction instanceof PointerArithmetic arithmetic) {
        Value right = pop(values);
        Value left = pop(values);
        values.add(pointerArithmetic(context, arithmetic.expression(), left, right));
      } else if (instruction instanceof Binary binary) {
        Value right = pop(values);
        Value left = pop(values);
        values.add(context.binaryValue(binary.expression(), left, right));
      } else if (instruction instanceof Assign assign) {
        context.assign(assign.destination(), pop(values));
      } else if (instruction instanceof CheckDeclaration check) {
        context.checkDeclaration(check.declaration());
      } else if (instruction instanceof Declare declare) {
        context.declareValue(declare.declaration(), declare.initialized() ? pop(values) : null);
      } else if (instruction instanceof Assume assume) {
        var condition = truth(pop(values));
        context.history.data.add(assume.truth() ? condition : bool.not(condition));
      } else if (instruction instanceof CheckCall check) {
        context.checkCall(check.edge());
      } else if (instruction instanceof EnterCall enter) {
        int count = enter.edge().getArguments().size();
        List<Value> arguments = List.copyOf(values.subList(values.size() - count, values.size()));
        values.subList(values.size() - count, values.size()).clear();
        context.enterCall(enter.edge(), arguments);
      } else if (instruction instanceof LeaveCall leave) {
        context.stack.remove(context.stack.size() - 1);
        if (leave.edge().getFunctionCall() instanceof CFunctionCallAssignmentStatement) {
          if (context.returned == null) {
            throw new Unsupported("missing scalar return value");
          }
          values.add(context.returned);
        }
      } else if (instruction instanceof Spawn spawn) {
        values.add(context.externalImmediate(spawn.call(), pop(values)));
      } else if (instruction instanceof External external) {
        values.add(context.externalImmediate(external.call()));
      } else if (instruction instanceof Join join) {
        awaitInstruction(context, pc, values, "exit:" + context.joinActor(join.call()), null);
        return;
      } else if (instruction instanceof Lock lock) {
        String mutex = context.lockLocation(lock.call());
        awaitRead(context, pc, values, mutex, CNumericTypes.INT);
        return;
      } else if (instruction instanceof FinishLock lock) {
        values.add(
            context.finishLock(
                "mutex:" + directAddress(lock.call().getParameterExpressions().get(0)),
                pop(values)));
      } else if (instruction instanceof Fail fail) {
        throw new Unsupported(fail.reason());
      } else if (instruction instanceof Simple simple) {
        switch (simple) {
            // Lower each pure operand independently. The solver chooses how the
            // resulting read chains interleave before their common sequence point.
          case BEGIN_UNSEQUENCED ->
              context.group = new EvaluationGroup(context.last, List.of(), context.group);
          case NEXT_OPERAND -> {
            var group = java.util.Objects.requireNonNull(context.group);
            List<String> ends = new ArrayList<>(group.ends());
            ends.add(context.last);
            context.group = new EvaluationGroup(group.start(), List.copyOf(ends), group.parent());
            context.last = group.start();
          }
          case END_UNSEQUENCED -> {
            var group = java.util.Objects.requireNonNull(context.group);
            String join = context.event("operands evaluated");
            for (String end : group.ends()) {
              context.history.order.add(new Order(end, join));
            }
            context.group = group.parent();
          }
          case DISCARD -> pop(values);
          case ZERO -> values.add(number(CNumericTypes.INT, BigInteger.ZERO));
          case TARGET -> context.target = true;
          case RETURN_VALUE -> context.returned = pop(values);
          case RETURN_VOID, CLEAR_RETURN -> context.returned = null;
          default -> throw new AssertionError(simple);
        }
      } else {
        throw new AssertionError(instruction);
      }
      modularOutput.add(SymbolicThreadModularState.instruction(context.snapshot(pc + 1, values)));
    } catch (Infeasible infeasible) {
      // Blocking synchronization operation.
    } catch (Unsupported | UnsupportedMemory unsupported) {
      incomplete.add(unsupported.getMessage() + " at " + execution.edge().getFileLocation());
    } catch (SolverException failure) {
      throw new CPATransferException("Symbolic instruction feasibility failed", failure);
    }
  }

  /** Allocation events describe attempts; the allocation-success value controls existence. */
  private BooleanFormula objectExists(
      SymbolicHistory prefix, SymbolicMemoryModel.ObjectLayout object) throws Unsupported {
    if (!object.heap()) {
      return bool.makeTrue();
    }
    for (var event : prefix.events().values()) {
      if (event.allocation() != null && event.allocation().object().equals(object.name())) {
        return truth(new Value(event.allocation().success(), CNumericTypes.INT));
      }
    }
    return bool.makeFalse();
  }

  private void checkFieldOwner(Context context, Value base, CType owner)
      throws Unsupported, SolverException, InterruptedException {
    var prefix = context.history.build();
    List<BooleanFormula> valid = new ArrayList<>();
    for (var object : memory.objects()) {
      var exists = objectExists(prefix, object);
      if (bool.isFalse(exists)) {
        continue;
      }
      try {
        for (var address : memory.addressesOfType(object, owner)) {
          valid.add(
              bool.and(exists, bv.equal(base.formula(), number(base.type(), address).formula())));
        }
      } catch (UnsupportedMemory unsupported) {
        // Unsupported layouts cannot be silently used as owner objects.
      }
    }
    var guard = bool.or(valid);
    var invalid = new SymbolicHistory.Builder(prefix);
    invalid.data.add(bool.not(guard));
    checkInvalid(
        invalid.build(),
        prefix,
        "null/incompatible struct owner at " + context.edge.getFileLocation());
    context.history.data.add(guard);
  }

  /**
   * C treats a standalone object as an array of length one for pointer arithmetic. Check both
   * positions in the same live object before computing a result. In particular, never truncate a
   * large displacement to pointer width before checking it.
   */
  private Value pointerArithmetic(
      Context context, CBinaryExpression expression, Value left, Value right)
      throws Unsupported, SolverException, InterruptedException {
    boolean minus = expression.getOperator() == CBinaryExpression.BinaryOperator.MINUS;
    if (!minus
        && !(left.type().getCanonicalType() instanceof CPointerType)
        && right.type().getCanonicalType() instanceof CPointerType) {
      return pointerArithmetic(context, expression, right, left);
    }
    if (!(left.type().getCanonicalType() instanceof CPointerType pointer)) {
      throw new Unsupported("pointer arithmetic operands");
    }
    CType element = pointer.getType();
    int bytes = width(element) / machine.getSizeofCharInBits();
    var prefix = context.history.build();
    List<BooleanFormula> valid = new ArrayList<>();
    var resultType = expression.getExpressionType();
    var result = number(resultType, BigInteger.ZERO).formula();
    boolean difference = right.type().getCanonicalType() instanceof CPointerType;
    if (difference
        && (!minus
            || !SymbolicMemoryModel.sameCellType(
                element, ((CPointerType) right.type().getCanonicalType()).getType()))) {
      throw new Unsupported("incompatible pointer difference");
    }
    for (var object : memory.objects()) {
      if (!SymbolicMemoryModel.sameCellType(object.type(), element)
          || !heapCells.containsKey(object.name())) {
        continue;
      }
      var live = objectExists(prefix, object);
      if (bool.isFalse(live)) {
        continue;
      }
      for (int from = 0; from <= 1; from++) {
        var origin =
            number(left.type(), object.base().add(BigInteger.valueOf((long) from * bytes)));
        var startsHere = bool.and(live, bv.equal(left.formula(), origin.formula()));
        for (int to = 0; to <= 1; to++) {
          var target = object.base().add(BigInteger.valueOf((long) to * bytes));
          int displacement = minus ? from - to : to - from;
          if (!difference && displacement < 0 && !signed(right.type())) {
            continue;
          }
          var delta = BigInteger.valueOf(displacement);
          var other = number(right.type(), difference ? target : delta);
          var guard = bool.and(startsHere, bv.equal(right.formula(), other.formula()));
          valid.add(guard);
          result =
              bool.ifThenElse(
                  guard, number(resultType, difference ? delta : target).formula(), result);
        }
      }
    }
    var guard = bool.or(valid);
    var invalid = new SymbolicHistory.Builder(prefix);
    invalid.data.add(bool.not(guard));
    checkInvalid(
        invalid.build(),
        prefix,
        "out-of-bounds or unsupported pointer arithmetic at " + context.edge.getFileLocation());
    context.history.data.add(guard);
    return new Value(result, resultType);
  }

  /** A possible invalid pointer is an error candidate, never a proof of assertion failure. */
  private void checkInvalid(SymbolicHistory invalid, SymbolicHistory prefix, String reason)
      throws SolverException, InterruptedException {
    if (!checker.feasible(invalid, prefix)) {
      return;
    }
    if (heap != null && predicateDomain != null) {
      memoryRecoveries++;
      var candidate = SymbolicPathTrace.validate(invalid.trace(), checker);
      if (!candidate.validated()) {
        requestRefinement(candidate.recovery(), invalid);
        return;
      }
    }
    incomplete.add(reason);
  }

  private void requestRefinement(SymbolicPathTrace.Recovery recovered, SymbolicHistory candidate)
      throws InterruptedException {
    if (stateLimitReached) {
      return;
    }
    spuriousPaths++;
    requestedSites =
        predicateDomain == null
            ? SymbolicPathPrecision.requestRefinement(recovered.sites())
            : predicateDomain.refine(recovered, candidate, checker);
    if (predicateDomain != null && predicateDomain.continueBatch(spuriousPaths, requestedSites)) {
      // A rejected candidate can never contribute to a proof in this pass. Continue looking
      // for other relevant sites or a validated bug before installing the next precision.
      incomplete.add("spurious error paths pending batch refinement");
      return;
    }
    incomplete.add("spurious error path; refine " + requestedSites + " precision entries");
    stateLimitReached = true;
  }

  /** Fork once per region. Inside a region, alias choice and ordering share a single SMT model. */
  private void resolveMemory(
      Context context,
      SymbolicThreadExecution execution,
      List<Value> values,
      Value address,
      CType type,
      @Nullable Value stored)
      throws Unsupported, UnsupportedMemory, SolverException, InterruptedException {
    width(type);
    Map<String, List<BooleanFormula>> regions = new LinkedHashMap<>();
    var prefix = context.history.build();
    Set<String> initialized = new LinkedHashSet<>();
    if (heap == null) {
      prefix.writes().values().forEach(write -> initialized.add(write.location()));
    }
    for (var object : memory.objects()) {
      // A catalog entry is not an allocation. Existence is established only by this causal history.
      var exists = objectExists(prefix, object);
      if (bool.isFalse(exists)) {
        continue;
      }
      List<SymbolicMemoryModel.Cell> cells;
      try {
        cells = memory.cells(object);
      } catch (UnsupportedMemory unsupported) {
        continue;
      }
      for (var cell : cells) {
        var target = heapCells.get(cell.location());
        if ((heap == null ? !initialized.contains(cell.location()) : target == null)
            || !SymbolicMemoryModel.sameCellType(cell.type(), type)) {
          continue;
        }
        var guard =
            bool.and(
                exists,
                bv.equal(address.formula(), number(address.type(), cell.address()).formula()));
        String key = target == null ? cell.location() : target.region();
        regions.computeIfAbsent(key, unused -> new ArrayList<>()).add(guard);
      }
    }
    List<BooleanFormula> covered = new ArrayList<>();
    for (var entry : regions.entrySet()) {
      var guard = bool.or(entry.getValue());
      covered.add(guard);
      Context branch = new Context(execution, prefix);
      branch.history.data.add(guard);
      if (!checker.feasible(branch.history.build(), prefix)) {
        continue;
      }
      List<Value> operands = new ArrayList<>(values);
      var pointer = heap == null ? null : address.formula();
      if (stored == null) {
        awaitRead(branch, execution.pc(), operands, entry.getKey(), type, pointer);
      } else {
        branch.write(entry.getKey(), cast(stored, type), pointer);
        modularOutput.add(
            SymbolicThreadModularState.instruction(branch.snapshot(execution.pc() + 1, operands)));
      }
    }
    Context residual = new Context(execution, prefix);
    residual.history.data.add(bool.not(bool.or(covered)));
    checkInvalid(
        residual.history.build(),
        prefix,
        "unresolved/null/incompatible memory access at " + execution.edge().getFileLocation());
  }

  private void resolveInstruction(Pending pending, List<Resolved> sources)
      throws InterruptedException {
    Map<Object, List<SymbolicThreadExecution>> groups = new LinkedHashMap<>();
    for (var resolved : sources) {
      shutdown.shutdownIfNecessary();
      imports++;
      var execution = pending.execution();
      Context context = new Context(execution, resolved.history());
      List<Value> values = new ArrayList<>(execution.values());
      var instruction = program(execution.edge()).get(execution.pc());
      int next = execution.pc() + 1;
      if (instruction == Simple.INHERITED_ATOMICS) {
        // Recheck remaining inherited intervals at the same explicit instruction boundary.
        next = execution.pc();
      } else if (instruction instanceof Join) {
        String join = context.event("join " + pending.key().substring("exit:".length()));
        context.history.order.add(new Order(resolved.effect().event(), join));
        values.add(numberUncheckedZero());
      }
      var resumed = context.snapshot(next, values);
      if (combineAlternatives && resumed.child() == null) {
        Object key =
            List.of(
                resumed.withHistory(SymbolicHistory.empty()),
                resumed.current().history().skeleton());
        groups.computeIfAbsent(key, unused -> new ArrayList<>()).add(resumed);
      } else {
        modularOutput.add(SymbolicThreadModularState.instruction(resumed));
      }
    }
    for (var group : groups.values()) {
      var execution = group.get(0);
      var histories = group.stream().map(e -> e.current().history()).distinct().toList();
      if (histories.size() > 1) {
        execution = execution.withHistory(SymbolicHistory.combine(histories, fmgr));
        alternativesCombined += histories.size() - 1;
        combinedBatches++;
      }
      modularOutput.add(SymbolicThreadModularState.instruction(execution));
    }
  }

  private Value numberUncheckedZero() {
    return new Value(
        bv.makeBitvector(machine.getSizeof(CNumericTypes.INT) * machine.getSizeofCharInBits(), 0),
        CNumericTypes.INT);
  }

  @Override
  public void close() {
    checker.close();
  }

  private boolean withinBounds(SymbolicHistory history) {
    if (history.events().size() > maxEvents) {
      incomplete.add("history event bound " + maxEvents);
      return false;
    }
    long actors =
        history.events().values().stream().map(SymbolicHistory.Event::actor).distinct().count();
    if (actors > maxThreads) {
      incomplete.add("thread-instance bound " + maxThreads);
      return false;
    }
    return true;
  }

  private boolean register(SymbolicThreadState state) {
    if (states.add(state) && states.size() > maxStates) {
      incomplete.add("local state bound " + maxStates);
      stateLimitReached = true;
      return false;
    }
    return true;
  }

  private void publish(String location, Effect effect) {
    if (effects.computeIfAbsent(location, unused -> new LinkedHashSet<>()).add(effect)) {
      effectCount++;
      if (reuseEffects) {
        effectSequence.computeIfAbsent(location, unused -> new ArrayList<>()).add(effect);
        for (var request : subscribers.getOrDefault(location, Set.of())) {
          dirtyRequests
              .computeIfAbsent(request.source, unused -> new LinkedHashSet<>())
              .add(request);
        }
      }
    }
  }

  private static String functionName(CFunctionCallExpression call) {
    return call.getFunctionNameExpression() instanceof CIdExpression id ? id.getName() : "";
  }

  private int width(CType type) throws Unsupported {
    CType canonical = type.getCanonicalType();
    if (canonical instanceof CPointerType) {
      return machine.getSizeofPtr() * machine.getSizeofCharInBits();
    }
    if (canonical instanceof CSimpleType simple
        && (simple.getType() == CBasicType.INT
            || simple.getType() == CBasicType.CHAR
            || simple.getType() == CBasicType.BOOL)) {
      return machine.getSizeof(simple) * machine.getSizeofCharInBits();
    }
    throw new Unsupported("unsupported scalar type " + type);
  }

  private boolean signed(CType type) {
    return type.getCanonicalType() instanceof CSimpleType simple && machine.isSigned(simple);
  }

  private Value number(CType type, BigInteger value) throws Unsupported {
    return new Value(bv.makeBitvector(width(type), value), type);
  }

  private Value fresh(CType type, String name) throws Unsupported {
    return new Value(bv.makeVariable(width(type), "stm.value." + name), type);
  }

  private BooleanFormula truth(Value value) {
    return bool.not(bv.equal(value.formula(), bv.makeBitvector(bv.getLength(value.formula()), 0)));
  }

  private Value cast(Value value, CType type) throws Unsupported {
    if (memory != null) {
      boolean fromPointer = value.type().getCanonicalType() instanceof CPointerType;
      boolean toPointer = type.getCanonicalType() instanceof CPointerType;
      boolean toBool =
          type.getCanonicalType() instanceof CSimpleType simple
              && simple.getType() == CBasicType.BOOL;
      if ((fromPointer && !toPointer && !toBool)
          || (!fromPointer
              && toPointer
              && !value.formula().equals(bv.makeBitvector(bv.getLength(value.formula()), 0)))) {
        throw new Unsupported("integer/pointer cast");
      }
    }
    int bits = width(type);
    int old = bv.getLength(value.formula());
    BitvectorFormula result = value.formula();
    if (type.getCanonicalType() instanceof CSimpleType simple
        && simple.getType() == CBasicType.BOOL) {
      result = bool.ifThenElse(truth(value), bv.makeBitvector(bits, 1), bv.makeBitvector(bits, 0));
    } else if (bits < old) {
      result = bv.extract(result, bits - 1, 0);
    } else if (bits > old) {
      result = bv.extend(result, bits - old, signed(value.type()));
    }
    return new Value(result, type);
  }

  private Value booleanValue(BooleanFormula condition, CType type) throws Unsupported {
    int bits = width(type);
    return new Value(
        bool.ifThenElse(condition, bv.makeBitvector(bits, 1), bv.makeBitvector(bits, 0)), type);
  }

  private final class Context {
    final SymbolicThreadState source;
    final CFAEdge edge;
    final String stepId;
    final List<Effect> choices;
    final SymbolicHistory.Builder history;
    final Map<String, Value> locals;
    final List<CFunctionSummaryEdge> stack;
    final Map<String, String> handles;
    final Set<String> heldLocks;
    final List<String> atomicStack;
    final Set<String> pendingWrites;
    final Set<String> toPublish = new LinkedHashSet<>();
    final Set<String> completedAtomics = new LinkedHashSet<>();
    private int choiceIndex;
    private int eventIndex;
    private int freshIndex;
    private @Nullable EvaluationGroup group;
    private String last;
    private @Nullable Value returned;
    private @Nullable SymbolicThreadState child;
    private boolean target;
    private boolean exited;

    Context(SymbolicThreadState pSource, CFAEdge pEdge, List<Effect> pChoices) throws Infeasible {
      source = pSource;
      edge = pEdge;
      choices = pChoices;
      history = new SymbolicHistory.Builder(source.history());
      locals = new LinkedHashMap<>(source.locals());
      stack = new ArrayList<>(source.stack());
      handles = new LinkedHashMap<>(source.handles());
      heldLocks = new LinkedHashSet<>(source.heldLocks());
      atomicStack = new ArrayList<>(source.atomicStack());
      pendingWrites = new LinkedHashSet<>(source.pendingWrites());
      returned = source.returned();
      last = source.last();
      stepId = source.actor() + "/" + source.step();
      int edgeId = edgeIds.computeIfAbsent(edge, unused -> edgeIds.size());
      SymbolicPathPrecision.step(stepId, edgeId);
      Integer prior = history.steps.putIfAbsent(stepId, edgeId);
      if (prior != null && prior != edgeId) {
        throw new Infeasible();
      }
      event(edge.getFileLocation() + ": " + edge.getDescription());
    }

    Context(SymbolicThreadExecution execution, SymbolicHistory imported) {
      source = execution.source();
      edge = execution.edge();
      choices = List.of();
      var state = execution.current();
      history = new SymbolicHistory.Builder(imported);
      locals = new LinkedHashMap<>(state.locals());
      stack = new ArrayList<>(state.stack());
      handles = new LinkedHashMap<>(state.handles());
      heldLocks = new LinkedHashSet<>(state.heldLocks());
      atomicStack = new ArrayList<>(state.atomicStack());
      pendingWrites = new LinkedHashSet<>(state.pendingWrites());
      returned = state.returned();
      last = state.last();
      target = state.target();
      exited = state.exited();
      stepId = source.actor() + "/" + source.step();
      toPublish.addAll(execution.toPublish());
      completedAtomics.addAll(execution.completedAtomics());
      child = execution.child();
      eventIndex = execution.eventIndex();
      freshIndex = execution.freshIndex();
      group = execution.group();
    }

    SymbolicThreadExecution snapshot(int pc, List<Value> values) {
      return new SymbolicThreadExecution(
          source,
          edge,
          pc,
          freeze(false),
          values,
          toPublish,
          completedAtomics,
          child,
          eventIndex,
          freshIndex,
          group);
    }

    void checkCall(CFunctionCallEdge call) throws Unsupported {
      String name = functionName(call.getFunctionCallExpression());
      if (stack.stream().anyMatch(frame -> frame.getFunctionEntry().getFunctionName().equals(name))
          || source.node().getFunctionName().equals(name)) {
        throw new Unsupported("recursive calls");
      }
    }

    void enterCall(CFunctionCallEdge call, List<Value> arguments) throws Unsupported {
      var parameters = call.getSuccessor().getFunctionParameters();
      // All arguments have already executed. Only fixed formals have names. Access
      // to extra arguments through va_start/va_arg remains unsupported.
      if (arguments.size() < parameters.size()
          || (arguments.size() > parameters.size()
              && (heap == null
                  || !call.getSuccessor().getFunctionDefinition().getType().takesVarArgs()))) {
        throw new Unsupported("call arity");
      }
      for (int i = 0; i < parameters.size(); i++) {
        assignLocal(
            parameters.get(i).getQualifiedName(), parameters.get(i).getType(), arguments.get(i));
      }
      stack.add(call.getSummaryEdge());
      returned = null;
    }

    void checkDeclaration(CVariableDeclaration declaration) throws Unsupported {
      width(declaration.getType());
      if (memory == null
          && declaration.getType().getCanonicalType() instanceof CPointerType
          && declaration.isGlobal()) {
        throw new Unsupported("shared pointer objects");
      }
    }

    String joinActor(CFunctionCallExpression call) throws Unsupported {
      var args = call.getParameterExpressions();
      if (args.size() != 2 || !isZero(args.get(1)) || !(args.get(0) instanceof CIdExpression id)) {
        throw new Unsupported("indirect thread join/result pointer");
      }
      String actor = handles.get(id.getDeclaration().getQualifiedName());
      if (actor == null) {
        throw new Unsupported("join without a known creation");
      }
      return actor;
    }

    String lockLocation(CFunctionCallExpression call) throws Unsupported, Infeasible {
      String mutex = "mutex:" + directAddress(call.getParameterExpressions().get(0));
      if (heldLocks.contains(mutex)) {
        throw new Infeasible();
      }
      return mutex;
    }

    Value finishLock(String mutex, Value previous) throws Unsupported {
      history.data.add(bool.not(truth(previous)));
      // The write shares the read event: one indivisible mutex RMW.
      recordWrite(last, mutex, number(CNumericTypes.INT, BigInteger.ONE), null);
      heldLocks.add(mutex);
      return number(CNumericTypes.INT, BigInteger.ZERO);
    }

    void checkIdentifier(CIdExpression id) throws Unsupported {
      String name = id.getDeclaration().getQualifiedName();
      if (handles.containsKey(name) || mutexDeclarations.contains(name)) {
        throw new Unsupported("ordinary access to a synchronization object");
      }
    }

    Value atom(CExpression expression) throws Unsupported {
      CType type = expression.getExpressionType();
      if (memory != null) {
        try {
          if (expression instanceof CStringLiteralExpression literal) {
            var pointer = new CPointerType(false, false, literal.getExpressionType().getType());
            return number(pointer, memory.literalAddress(literal.toASTString()));
          }
          CExpression function = expression;
          if (function instanceof CUnaryExpression address
              && address.getOperator() == CUnaryExpression.UnaryOperator.AMPER) {
            function = address.getOperand();
          }
          if (function instanceof CIdExpression id
              && id.getDeclaration() instanceof CFunctionDeclaration) {
            return number(CPointerType.POINTER_TO_VOID, memory.functionAddress(id.getName()));
          }
        } catch (UnsupportedMemory unsupported) {
          throw new Unsupported(unsupported.getMessage());
        }
      }
      if (expression instanceof CIntegerLiteralExpression integer) {
        return number(type, integer.getValue());
      }
      if (expression instanceof CCharLiteralExpression character) {
        return number(type, BigInteger.valueOf(character.getCharacter()));
      }
      if (expression instanceof CIdExpression id) {
        checkIdentifier(id);
        String name = id.getDeclaration().getQualifiedName();
        Value value = locals.get(name);
        if (value == null) {
          throw new Unsupported("unknown local " + name);
        }
        return value;
      }
      if (expression instanceof CUnaryExpression unary
          && unary.getOperator() == CUnaryExpression.UnaryOperator.SIZEOF) {
        return number(type, machine.getSizeof(unary.getOperand().getExpressionType()));
      }
      if (expression instanceof CTypeIdExpression sizeof
          && sizeof.getOperator() == CTypeIdExpression.TypeIdOperator.SIZEOF) {
        return number(type, machine.getSizeof(sizeof.getType()));
      }
      throw new Unsupported("expression " + expression.toASTString());
    }

    Value unaryValue(CUnaryExpression unary, Value value) throws Unsupported {
      CType type = unary.getExpressionType();
      Value operand = cast(value, type);
      return switch (unary.getOperator()) {
        case MINUS -> new Value(bv.negate(operand.formula()), type);
        case TILDE -> new Value(bv.not(operand.formula()), type);
        default -> throw new Unsupported("unary operation " + unary.getOperator());
      };
    }

    String event(String description) {
      return event(description, null, false);
    }

    String event(String description, @Nullable Allocation allocation, boolean spawn) {
      String id = stepId + "/" + eventIndex++;
      history.event(
          id,
          source.actor(),
          description,
          last,
          SymbolicPathPrecision.site(edgeIds.get(edge)),
          allocation,
          spawn);
      last = id;
      return id;
    }

    Effect receive(String key) throws LegacyNeedEffect, Infeasible {
      if (choiceIndex == choices.size()) {
        throw new LegacyNeedEffect(key, history.build());
      }
      Effect effect = choices.get(choiceIndex++);
      imports++;
      if (!history.include(effect.history())) {
        throw new Infeasible();
      }
      return effect;
    }

    Value read(String location, CType type) throws LegacyNeedEffect, Infeasible, Unsupported {
      Effect sourceEffect = receive(location);
      Access write = history.writes.get(sourceEffect.event());
      if (write == null || !write.location().equals(location)) {
        throw new Infeasible();
      }
      String id = event("read " + location);
      Value value = fresh(type, id);
      Read read = new Read(new Access(id, location, value.formula()), sourceEffect.event());
      if (!history.includeRead(read)) {
        throw new Infeasible();
      }
      return value;
    }

    void write(String location, Value value) {
      var cell = heapCells.get(location);
      write(cell == null ? location : cell.region(), value, cell == null ? null : cell.address());
    }

    // Keep an occurrence identity while its defining expression may be projected away.
    private @Nullable BitvectorFormula addressSlot(
        SymbolicHistory.Builder targetHistory, String id, @Nullable BitvectorFormula address) {
      if (address == null || fmgr.extractVariableNames(address).isEmpty()) {
        return address;
      }
      var slot = bv.makeVariable(bv.getLength(address), "stm.value." + id + ".address");
      targetHistory.data.add(bv.equal(slot, address));
      return slot;
    }

    void write(String location, Value value, @Nullable BitvectorFormula address) {
      recordWrite(event("write " + location), location, value, address);
    }

    private void recordWrite(
        String id, String location, Value value, @Nullable BitvectorFormula address) {
      boolean visible =
          predicateDomain == null || predicateDomain.catalogue.retain(location, address);
      var dest = visible ? history : new SymbolicHistory.Builder();
      dest.writes.put(
          id,
          new Access(
              id,
              location,
              pruning.writeValue(dest, id, value.formula()),
              addressSlot(dest, id, address)));
      if (visible) {
        pendingWrites.add(id);
      } else {
        history.replayOnly(dest);
      }
    }

    void executeLegacy() throws LegacyNeedEffect, Infeasible, Unsupported {
      // A child created inside an atomic block inherits its open interval. It must be woken
      // by the matching end even when that block publishes no ordinary shared writes.
      for (String begin : ImmutableList.copyOf(history.atomicEnds.keySet())) {
        if (history.atomicEnds.get(begin).isEmpty()
            && !history.events.get(begin).actor().equals(source.actor())) {
          receive("atomic:" + begin);
        }
      }
      if (edge instanceof CAssumeEdge assume) {
        Value value = eval(assume.getExpression());
        history.data.add(assume.getTruthAssumption() ? truth(value) : bool.not(truth(value)));
      } else if (edge instanceof CDeclarationEdge declaration) {
        if (declaration.getDeclaration() instanceof CVariableDeclaration variable) {
          declare(variable);
        }
      } else if (edge instanceof CFunctionCallEdge call) {
        String name = functionName(call.getFunctionCallExpression());
        if (isError(name)) {
          target = true;
        } else {
          if (stack.stream()
                  .anyMatch(frame -> frame.getFunctionEntry().getFunctionName().equals(name))
              || source.node().getFunctionName().equals(name)) {
            throw new Unsupported("recursive calls");
          }
          List<Value> arguments = new ArrayList<>();
          if (call.getArguments().stream().mapToInt(SymbolicThreadTransfer::sharedReads).sum()
              > 1) {
            throw new Unsupported("multiple unsequenced shared reads in call arguments");
          }
          for (CExpression argument : call.getArguments()) {
            arguments.add(eval(argument));
          }
          var parameters = call.getSuccessor().getFunctionParameters();
          if (arguments.size() != parameters.size()) {
            throw new Unsupported("variadic function calls");
          }
          for (int i = 0; i < arguments.size(); i++) {
            assignLocal(
                parameters.get(i).getQualifiedName(),
                parameters.get(i).getType(),
                arguments.get(i));
          }
          stack.add(call.getSummaryEdge());
          returned = null;
        }
      } else if (edge instanceof CFunctionReturnEdge ret) {
        stack.remove(stack.size() - 1);
        if (ret.getFunctionCall() instanceof CFunctionCallAssignmentStatement assignment) {
          if (returned == null) {
            throw new Unsupported("missing scalar return value");
          }
          assign(assignment.getLeftHandSide(), returned);
        }
        returned = null;
      } else if (edge instanceof CReturnStatementEdge ret) {
        returned = ret.getExpression().isPresent() ? eval(ret.getExpression().orElseThrow()) : null;
      } else if (edge instanceof CStatementEdge statement) {
        statement(statement.getStatement());
      } else if (!(edge instanceof BlankEdge)) {
        throw new Unsupported("unsupported CFA edge " + edge.getEdgeType());
      }
      if (atomicStack.isEmpty()) {
        toPublish.addAll(pendingWrites);
        pendingWrites.clear();
      }
    }

    void declare(CVariableDeclaration declaration)
        throws LegacyNeedEffect, Infeasible, Unsupported {
      if (declaration.getCStorageClass() == CStorageClass.EXTERN
          || mutexDeclarations.contains(declaration.getQualifiedName())) {
        declareValue(declaration, null);
      } else {
        checkDeclaration(declaration);
        Value value =
            declaration.getInitializer() instanceof CInitializerExpression initializer
                ? eval(initializer.getExpression())
                : null;
        declareValue(declaration, value);
      }
    }

    void declareValue(CVariableDeclaration declaration, @Nullable Value initializerValue)
        throws Unsupported {
      if (declaration.getCStorageClass() == CStorageClass.EXTERN) {
        return; // A declaration is not a zero-initializing definition.
      }
      String name = declaration.getQualifiedName();
      if (mutexDeclarations.contains(name)) {
        // Only direct, statically identified mutex objects are supported.
        if (!declaration.isGlobal()) {
          throw new Unsupported("local mutex objects");
        }
        if (declaration.getInitializer() != null
            && !zeroInitializer(declaration.getInitializer())) {
          throw new Unsupported("non-default mutex initializer");
        }
        write("mutex:" + name, number(CNumericTypes.INT, BigInteger.ZERO));
        return;
      }
      CType type = declaration.getType();
      checkDeclaration(declaration);
      Value value;
      if (declaration.getInitializer() == null) {
        value =
            declaration.isGlobal()
                ? number(type, BigInteger.ZERO)
                : fresh(type, stepId + ".uninitialized." + name);
      } else if (initializerValue != null) {
        value = cast(initializerValue, type);
      } else {
        throw new Unsupported("aggregate initializer");
      }
      if (declaration.isGlobal()) {
        write(name, value);
      } else {
        assignLocal(name, type, value);
      }
    }

    void assignLocal(String name, CType type, Value rhs) throws Unsupported {
      Value next = fresh(type, stepId + ".local." + name + "." + freshIndex++);
      history.data.add(bv.equal(next.formula(), cast(rhs, type).formula()));
      locals.put(name, next);
    }

    void assign(CExpression lhs, Value rhs) throws Unsupported {
      if (!(lhs instanceof CIdExpression id)) {
        throw new Unsupported("indirect/aggregate assignment " + lhs.toASTString());
      }
      String name = id.getDeclaration().getQualifiedName();
      if (handles.containsKey(name)) {
        throw new Unsupported("reassigned thread handle " + name);
      }
      if (id.getDeclaration() instanceof CVariableDeclaration variable && variable.isGlobal()) {
        if (memory == null && id.getExpressionType().getCanonicalType() instanceof CPointerType) {
          throw new Unsupported("shared pointer assignment");
        }
        write(name, cast(rhs, id.getExpressionType()));
      } else {
        assignLocal(name, id.getExpressionType(), rhs);
      }
    }

    void statement(CStatement statement) throws LegacyNeedEffect, Infeasible, Unsupported {
      if (statement instanceof CFunctionCall call) {
        Value result = external(call.getFunctionCallExpression());
        if (statement instanceof CFunctionCallAssignmentStatement assignment) {
          assign(assignment.getLeftHandSide(), result);
        }
      } else if (statement instanceof CAssignment assignment) {
        if (!(assignment.getRightHandSide() instanceof CExpression expression)) {
          throw new Unsupported("unsupported assignment RHS");
        }
        assign(assignment.getLeftHandSide(), eval(expression));
      } else if (statement instanceof CExpressionStatement expression) {
        eval(expression.getExpression());
      } else {
        throw new Unsupported("unsupported statement " + statement.toASTString());
      }
    }

    Value external(CFunctionCallExpression call) throws LegacyNeedEffect, Infeasible, Unsupported {
      String name = functionName(call);
      if (name.equals("__VERIFIER_assume")) {
        history.data.add(truth(eval(call.getParameterExpressions().get(0))));
        return number(CNumericTypes.INT, BigInteger.ZERO);
      }
      if (name.equals("pthread_join")) {
        String actor = joinActor(call);
        Effect exit = receive("exit:" + actor);
        String join = event("join " + actor);
        history.order.add(new Order(exit.event(), join));
        return number(CNumericTypes.INT, BigInteger.ZERO);
      }
      if (name.equals("pthread_mutex_lock")) {
        String mutex = lockLocation(call);
        return finishLock(mutex, read(mutex, CNumericTypes.INT));
      }
      return externalImmediate(call);
    }

    Value allocate(CFunctionCallExpression call) throws Unsupported, UnsupportedMemory {
      if (!source.actor().equals("main")
          || history.events.values().stream().anyMatch(SymbolicHistory.Event::spawn)) {
        throw new Unsupported("allocation after thread creation");
      }
      String name = "heap:" + edgeIds.get(edge);
      if (history.events.values().stream()
          .anyMatch(
              event -> event.allocation() != null && event.allocation().object().equals(name))) {
        throw new Unsupported("repeated allocation site");
      }
      var object = memory.object(name);
      List<SymbolicMemoryModel.Cell> cells;
      try {
        cells = memory.cells(object);
      } catch (UnsupportedMemory layout) {
        if (heap == null) {
          throw layout;
        }
        // A pointer can be passed around without accessing an opaque layout. The same
        // layout is excluded from resolveMemory, so an actual access remains incomplete.
        cells = List.of();
      }
      Value success = fresh(CNumericTypes.INT, stepId + ".success");
      String allocation = event("allocate " + name, new Allocation(name, success.formula()), false);
      for (var cell : cells) {
        write(
            cell.location(), fresh(cell.type(), allocation + ".uninitialized." + cell.location()));
      }
      // malloc may fail. Uninitialized bytes are fresh once per allocation, not once per read.
      return new Value(
          bool.ifThenElse(
              truth(success),
              number(call.getExpressionType(), object.base()).formula(),
              number(call.getExpressionType(), BigInteger.ZERO).formula()),
          call.getExpressionType());
    }

    Value externalImmediate(CFunctionCallExpression call) throws Unsupported, Infeasible {
      return externalImmediate(call, null);
    }

    Value externalImmediate(CFunctionCallExpression call, @Nullable Value threadArgument)
        throws Unsupported, Infeasible {
      String name = functionName(call);
      // Standard C abort has no normal successor and cannot publish a thread
      // completion for pthread_join. Prefix effects remain available to other
      // threads before termination. Needed by unchanged SV-COMP assume helpers.
      if (name.equals("abort")) {
        throw new Infeasible();
      }
      List<CExpression> args = call.getParameterExpressions();
      Value zero = number(CNumericTypes.INT, BigInteger.ZERO);
      if (isError(name)) {
        target = true;
      } else if (name.startsWith("__VERIFIER_nondet_")) {
        if (memory != null && call.getExpressionType().getCanonicalType() instanceof CPointerType) {
          throw new Unsupported("nondeterministic pointer provenance");
        }
        return fresh(call.getExpressionType(), stepId + ".nondet." + freshIndex++);
      } else if (name.equals("pthread_create")) {
        if (args.size() != 4 || !isZero(args.get(1))) {
          throw new Unsupported("pthread_create attributes/signature");
        }
        String handle = directAddress(args.get(0));
        if (handles.containsKey(handle)) {
          throw new Unsupported("reused thread handle " + handle);
        }
        CExpression function = args.get(2);
        if (function instanceof CUnaryExpression address
            && address.getOperator() == CUnaryExpression.UnaryOperator.AMPER) {
          function = address.getOperand();
        }
        if (!(function instanceof CIdExpression id)
            || !(cfa.getFunctionHead(id.getName()) instanceof CFunctionEntryNode entry)) {
          throw new Unsupported("indirect or undefined thread entry");
        }
        if (threadArgument == null && !isZero(args.get(3))) {
          throw new Unsupported("non-null thread argument");
        }
        String spawn = event("spawn " + id.getName(), null, memory != null);
        String actor = spawn + ".child";
        handles.put(handle, actor);
        Map<String, Value> parameters = new LinkedHashMap<>();
        if (entry.getFunctionParameters().size() != 1) {
          throw new Unsupported("thread entry signature");
        }
        var parameter = entry.getFunctionParameters().get(0);
        parameters.put(
            parameter.getQualifiedName(),
            threadArgument == null
                ? number(parameter.getType(), BigInteger.ZERO)
                : cast(threadArgument, parameter.getType()));
        child =
            new SymbolicThreadState(
                actor,
                entry,
                0,
                ImmutableMap.copyOf(parameters),
                List.of(),
                Map.of(),
                Set.of(),
                List.of(),
                Set.of(),
                spawn,
                history.build(),
                null,
                false,
                false);
      } else if (name.equals("pthread_exit")) {
        if (args.size() != 1 || !isZero(args.get(0))) {
          throw new Unsupported("non-null pthread_exit result");
        }
        exited = true;
      } else if (name.equals("__VERIFIER_atomic_begin")) {
        String begin = event("atomic begin");
        history.atomicEnds.put(begin, "");
        atomicStack.add(begin);
      } else if (name.equals("__VERIFIER_atomic_end")) {
        if (atomicStack.isEmpty()) {
          throw new Unsupported("unmatched atomic end");
        }
        String begin = atomicStack.remove(atomicStack.size() - 1);
        history.atomicEnds.put(begin, event("atomic end"));
        completedAtomics.add(begin);
      } else if (name.startsWith("pthread_mutex_")) {
        String mutex = "mutex:" + directAddress(args.get(0));
        if (name.equals("pthread_mutex_unlock")) {
          if (!heldLocks.remove(mutex)) {
            throw new Unsupported("unlock without ownership");
          }
          write(mutex, zero);
        } else if (name.equals("pthread_mutex_init") && args.size() == 2 && isZero(args.get(1))) {
          throw new Unsupported("dynamic mutex initialization (use static mutexes)");
        } else {
          throw new Unsupported("mutex operation " + name);
        }
      } else {
        throw new Unsupported("external call " + call.toASTString());
      }
      return zero;
    }

    Value binaryValue(CBinaryExpression binary, Value left, Value right) throws Unsupported {
      CType type = binary.getExpressionType();
      CType calculation = binary.getCalculationType();
      var a = left.formula();
      var b = right.formula();
      boolean sign = signed(calculation);
      BooleanFormula comparison =
          switch (binary.getOperator()) {
            case EQUALS -> bv.equal(a, b);
            case NOT_EQUALS -> bool.not(bv.equal(a, b));
            case LESS_THAN -> bv.lessThan(a, b, sign);
            case LESS_EQUAL -> bv.lessOrEquals(a, b, sign);
            case GREATER_THAN -> bv.greaterThan(a, b, sign);
            case GREATER_EQUAL -> bv.greaterOrEquals(a, b, sign);
            default -> null;
          };
      if (comparison != null) {
        return booleanValue(comparison, type);
      }
      BitvectorFormula value =
          switch (binary.getOperator()) {
            case PLUS -> bv.add(a, b);
            case MINUS -> bv.subtract(a, b);
            case MULTIPLY -> bv.multiply(a, b);
            case BINARY_AND -> bv.and(a, b);
            case BINARY_OR -> bv.or(a, b);
            case BINARY_XOR -> bv.xor(a, b);
            default -> throw new Unsupported("arithmetic operation " + binary.getOperator());
          };
      return cast(new Value(value, calculation), type);
    }

    Value eval(CExpression expression) throws LegacyNeedEffect, Infeasible, Unsupported {
      if (expression instanceof CIdExpression id
          && id.getDeclaration() instanceof CVariableDeclaration variable
          && variable.isGlobal()) {
        checkIdentifier(id);
        String name = id.getDeclaration().getQualifiedName();
        if (!definedGlobals.contains(name)) {
          throw new Unsupported("undefined external global " + name);
        }
        return read(name, expression.getExpressionType());
      }
      if (expression instanceof CCastExpression cast) {
        return cast(eval(cast.getOperand()), expression.getExpressionType());
      }
      if (expression instanceof CUnaryExpression unary
          && unary.getOperator() != CUnaryExpression.UnaryOperator.SIZEOF) {
        return unaryValue(unary, eval(unary.getOperand()));
      }
      if (expression instanceof CBinaryExpression binary) {
        if (sharedReads(binary.getOperand1()) > 0 && sharedReads(binary.getOperand2()) > 0) {
          throw new Unsupported("multiple unsequenced shared reads in one expression");
        }
        CType calculation = binary.getCalculationType();
        if (calculation.getCanonicalType() instanceof CPointerType) {
          throw new Unsupported("pointer operation");
        }
        Value left = cast(eval(binary.getOperand1()), calculation);
        Value right = cast(eval(binary.getOperand2()), calculation);
        return binaryValue(binary, left, right);
      }
      return atom(expression);
    }

    SymbolicThreadState freeze() {
      return freeze(true);
    }

    SymbolicThreadState freeze(boolean completedEdge) {
      return new SymbolicThreadState(
          source.actor(),
          completedEdge ? edge.getSuccessor() : source.node(),
          source.step() + (completedEdge ? 1 : 0),
          ImmutableMap.copyOf(locals),
          ImmutableList.copyOf(stack),
          ImmutableMap.copyOf(handles),
          ImmutableSet.copyOf(heldLocks),
          ImmutableList.copyOf(atomicStack),
          ImmutableSet.copyOf(pendingWrites),
          last,
          history.build(),
          returned,
          target,
          exited);
    }
  }

  private static boolean isError(String name) {
    return name.equals("__VERIFIER_error") || name.equals("__assert_fail");
  }

  private static boolean isZero(CExpression expression) {
    if (expression instanceof CCastExpression cast) {
      return isZero(cast.getOperand());
    }
    return expression instanceof CIntegerLiteralExpression integer
        && integer.getValue().signum() == 0;
  }

  private static boolean zeroInitializer(CInitializer initializer) {
    if (initializer instanceof CInitializerExpression expression) {
      return isZero(expression.getExpression());
    }
    return initializer instanceof CInitializerList list
        && list.getInitializers().stream().allMatch(SymbolicThreadTransfer::zeroInitializer);
  }

  private static String directAddress(CExpression expression) throws Unsupported {
    if (expression instanceof CUnaryExpression unary
        && unary.getOperator() == CUnaryExpression.UnaryOperator.AMPER
        && unary.getOperand() instanceof CIdExpression id) {
      return id.getDeclaration().getQualifiedName();
    }
    throw new Unsupported("non-direct synchronization address " + expression.toASTString());
  }

  private static int addressReads(CExpression expression) {
    if (expression instanceof CPointerExpression pointer) {
      return sharedReads(pointer.getOperand());
    }
    if (expression instanceof CFieldReference field) {
      return field.isPointerDereference()
          ? sharedReads(field.getFieldOwner())
          : addressReads(field.getFieldOwner());
    }
    return 0;
  }

  private static int sharedReads(CExpression expression) {
    if (expression instanceof CIdExpression id
        && id.getDeclaration() instanceof CVariableDeclaration variable
        && variable.isGlobal()) {
      return 1;
    }
    if (expression instanceof CCastExpression cast) {
      return sharedReads(cast.getOperand());
    }
    if (expression instanceof CUnaryExpression unary) {
      return unary.getOperator() == CUnaryExpression.UnaryOperator.SIZEOF
          ? 0
          : unary.getOperator() == CUnaryExpression.UnaryOperator.AMPER
              ? addressReads(unary.getOperand())
              : sharedReads(unary.getOperand());
    }
    if (expression instanceof CPointerExpression || expression instanceof CFieldReference) {
      return 1 + addressReads(expression);
    }
    if (expression instanceof CBinaryExpression binary) {
      return sharedReads(binary.getOperand1()) + sharedReads(binary.getOperand2());
    }
    return 0;
  }
}

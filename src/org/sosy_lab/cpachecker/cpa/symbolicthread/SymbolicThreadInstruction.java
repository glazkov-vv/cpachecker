// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import org.sosy_lab.cpachecker.cfa.ast.c.CBinaryExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CFunctionCallExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CUnaryExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CVariableDeclaration;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionCallEdge;
import org.sosy_lab.cpachecker.cfa.model.c.CFunctionReturnEdge;
import org.sosy_lab.cpachecker.cfa.types.c.CType;

/**
 * Elementary operations lowered once per original CFA edge. No operation recursively evaluates C.
 */
sealed interface SymbolicThreadInstruction {
  enum Simple implements SymbolicThreadInstruction {
    INHERITED_ATOMICS,
    BEGIN_UNSEQUENCED,
    NEXT_OPERAND,
    END_UNSEQUENCED,
    DISCARD,
    ZERO,
    TARGET,
    RETURN_VALUE,
    RETURN_VOID,
    CLEAR_RETURN,
    FINISH
  }

  record Atom(CExpression expression) implements SymbolicThreadInstruction {}

  record Address(String object, CType type) implements SymbolicThreadInstruction {}

  record Offset(java.math.BigInteger bytes, CType type, CType owner)
      implements SymbolicThreadInstruction {}

  record Load(CType type) implements SymbolicThreadInstruction {}

  record Store(CType type) implements SymbolicThreadInstruction {}

  record Initialize(String location, CType type, boolean explicit)
      implements SymbolicThreadInstruction {}

  record Allocate(CFunctionCallExpression call) implements SymbolicThreadInstruction {}

  record Cast(CType type) implements SymbolicThreadInstruction {}

  record Unary(CUnaryExpression expression) implements SymbolicThreadInstruction {}

  record PointerArithmetic(CBinaryExpression expression) implements SymbolicThreadInstruction {}

  record Binary(CBinaryExpression expression) implements SymbolicThreadInstruction {}

  record Assign(CExpression destination) implements SymbolicThreadInstruction {}

  record CheckDeclaration(CVariableDeclaration declaration) implements SymbolicThreadInstruction {}

  record Declare(CVariableDeclaration declaration, boolean initialized)
      implements SymbolicThreadInstruction {}

  record Assume(boolean truth) implements SymbolicThreadInstruction {}

  record CheckCall(CFunctionCallEdge edge) implements SymbolicThreadInstruction {}

  record EnterCall(CFunctionCallEdge edge) implements SymbolicThreadInstruction {}

  record LeaveCall(CFunctionReturnEdge edge) implements SymbolicThreadInstruction {}

  record Spawn(CFunctionCallExpression call) implements SymbolicThreadInstruction {}

  record External(CFunctionCallExpression call) implements SymbolicThreadInstruction {}

  record Join(CFunctionCallExpression call) implements SymbolicThreadInstruction {}

  record Lock(CFunctionCallExpression call) implements SymbolicThreadInstruction {}

  record FinishLock(CFunctionCallExpression call) implements SymbolicThreadInstruction {}

  record Fail(String reason) implements SymbolicThreadInstruction {}
}

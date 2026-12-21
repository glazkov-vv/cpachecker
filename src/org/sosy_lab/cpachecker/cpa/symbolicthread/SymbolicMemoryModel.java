// SPDX-License-Identifier: Apache-2.0
package org.sosy_lab.cpachecker.cpa.symbolicthread;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.checkerframework.checker.nullness.qual.Nullable;
import org.sosy_lab.cpachecker.cfa.ast.c.CDesignatedInitializer;
import org.sosy_lab.cpachecker.cfa.ast.c.CExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CFieldDesignator;
import org.sosy_lab.cpachecker.cfa.ast.c.CFunctionCallExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CInitializer;
import org.sosy_lab.cpachecker.cfa.ast.c.CInitializerExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CInitializerList;
import org.sosy_lab.cpachecker.cfa.ast.c.CIntegerLiteralExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CTypeIdExpression;
import org.sosy_lab.cpachecker.cfa.ast.c.CUnaryExpression;
import org.sosy_lab.cpachecker.cfa.types.MachineModel;
import org.sosy_lab.cpachecker.cfa.types.c.CBasicType;
import org.sosy_lab.cpachecker.cfa.types.c.CComplexType.ComplexTypeKind;
import org.sosy_lab.cpachecker.cfa.types.c.CCompositeType;
import org.sosy_lab.cpachecker.cfa.types.c.CPointerType;
import org.sosy_lab.cpachecker.cfa.types.c.CSimpleType;
import org.sosy_lab.cpachecker.cfa.types.c.CType;
import org.sosy_lab.cpachecker.cfa.types.c.CTypes;

/**
 * Finite, typed object layout, independent of the symbolic execution and ordering engines.
 *
 * <p>The catalog describes possible objects, never their existence on a path. Heap objects become
 * available only through allocation events in that path's immutable history. An allocation site may
 * execute once, before spawning threads. Object numbers occupy the upper half of a pointer; byte
 * offsets occupy the lower half. Arithmetic that could cross object boundaries is unsupported.
 */
final class SymbolicMemoryModel {
  static final class UnsupportedMemory extends Exception {
    UnsupportedMemory(String message) {
      super(message);
    }
  }

  record Cell(
      String location,
      BigInteger address,
      CType type,
      @Nullable CType owner,
      @Nullable String field) {}

  record ObjectLayout(String name, BigInteger base, CType type, boolean heap) {}

  record Initialization(Cell cell, @Nullable CExpression expression) {}

  private final MachineModel machine;
  private final int offsetBits;
  private final Map<String, ObjectLayout> objects = new LinkedHashMap<>();
  private final Map<String, BigInteger> symbols = new LinkedHashMap<>();

  SymbolicMemoryModel(MachineModel pMachine) {
    machine = pMachine;
    offsetBits = machine.getSizeofPtr() * machine.getSizeofCharInBits() / 2;
  }

  void register(String name, CType type, boolean heap) {
    objects.computeIfAbsent(
        name,
        unused ->
            new ObjectLayout(
                name, BigInteger.valueOf(objects.size() + 1L).shiftLeft(offsetBits), type, heap));
  }

  BigInteger functionAddress(String name) throws UnsupportedMemory {
    return symbolAddress("function:" + name);
  }

  // Model pooled string literals by identity. No readable or writable cells are registered
  // for these addresses, so a dereference goes to the ordinary invalid-access check.
  BigInteger literalAddress(String spelling) throws UnsupportedMemory {
    return symbolAddress("string:" + spelling);
  }

  private BigInteger symbolAddress(String key) throws UnsupportedMemory {
    BigInteger base =
        symbols.computeIfAbsent(
            key,
            unused ->
                BigInteger.ONE
                    .shiftLeft(2 * offsetBits - 1)
                    .add(BigInteger.valueOf(symbols.size() + 1L).shiftLeft(offsetBits)));
    if (base.bitLength() > 2 * offsetBits) {
      throw new UnsupportedMemory("symbol address bound");
    }
    return base;
  }

  ObjectLayout object(String name) throws UnsupportedMemory {
    var object = objects.get(name);
    if (object == null) {
      throw new UnsupportedMemory("address of unsupported/local object " + name);
    }
    if (objects.size() >= (1L << (offsetBits - 1))) {
      throw new UnsupportedMemory("memory object-number bound");
    }
    return object;
  }

  List<ObjectLayout> objects() {
    return List.copyOf(objects.values());
  }

  List<Cell> cells(ObjectLayout object) throws UnsupportedMemory {
    List<Cell> cells = new ArrayList<>();
    flatten(object.name(), object.base(), object.type(), cells);
    return List.copyOf(cells);
  }

  /** Include composite subobjects too: a field address requires a valid owner object. */
  List<BigInteger> addressesOfType(ObjectLayout object, CType type) throws UnsupportedMemory {
    List<BigInteger> result = new ArrayList<>();
    collectAddresses(object.base(), object.type(), type, result);
    return List.copyOf(result);
  }

  private void collectAddresses(
      BigInteger base, CType current, CType requested, List<BigInteger> out)
      throws UnsupportedMemory {
    if (sameCellType(current, requested)) {
      out.add(base);
    }
    if (current.getCanonicalType() instanceof CCompositeType composite) {
      checkStruct(composite);
      for (var member : composite.getMembers()) {
        collectAddresses(
            base.add(fieldOffset(composite, member.getName())), member.getType(), requested, out);
      }
    }
  }

  private void flatten(String name, BigInteger address, CType type, List<Cell> cells)
      throws UnsupportedMemory {
    flatten(name, address, type, cells, null, null);
  }

  private void flatten(
      String name,
      BigInteger address,
      CType type,
      List<Cell> cells,
      @Nullable CType owner,
      @Nullable String member)
      throws UnsupportedMemory {
    CType canonical = type.getCanonicalType();
    if (canonical instanceof CCompositeType composite) {
      checkStruct(composite);
      for (var field : composite.getMembers()) {
        flatten(
            name + "." + field.getName(),
            address.add(fieldOffset(composite, field.getName())),
            field.getType(),
            cells,
            composite,
            field.getName());
      }
    } else if (canonical instanceof CPointerType
        || (canonical instanceof CSimpleType simple
            && (simple.getType() == CBasicType.INT
                || simple.getType() == CBasicType.CHAR
                || simple.getType() == CBasicType.BOOL))) {
      cells.add(new Cell(name, address, type, owner, member));
    } else {
      throw new UnsupportedMemory("memory layout " + type);
    }
  }

  private void checkStruct(CCompositeType type) throws UnsupportedMemory {
    if (type.getKind() != ComplexTypeKind.STRUCT) {
      throw new UnsupportedMemory("overlapping union memory");
    }
    if (!type.hasKnownConstantSize()
        || machine.getSizeof(type).compareTo(BigInteger.ONE.shiftLeft(offsetBits)) >= 0) {
      throw new UnsupportedMemory("memory object size");
    }
  }

  BigInteger fieldOffset(CType type, String field) throws UnsupportedMemory {
    if (!(type.getCanonicalType() instanceof CCompositeType composite)) {
      throw new UnsupportedMemory("field of non-struct object");
    }
    checkStruct(composite);
    return machine
        .getFieldOffsetInBytes(composite, field)
        .orElseThrow(() -> new UnsupportedMemory("bit-field address"));
  }

  static boolean sameCellType(CType a, CType b) {
    return CTypes.copyDequalified(a.getCanonicalType())
        .equals(CTypes.copyDequalified(b.getCanonicalType()));
  }

  CType allocationType(CFunctionCallExpression call, @Nullable CType destination)
      throws UnsupportedMemory {
    if (call.getParameterExpressions().size() == 1) {
      var size = call.getParameterExpressions().get(0);
      // The C frontend normally constant-folds sizeof. Recover a typed layout only when the
      // destination identifies it and the exact byte size matches; never guess from width alone.
      if (size instanceof CIntegerLiteralExpression literal
          && destination != null
          && destination.getCanonicalType() instanceof CPointerType pointer
          && pointer.getType().hasKnownConstantSize()
          && machine.getSizeof(pointer.getType()).equals(literal.getValue())) {
        return pointer.getType();
      }
      if (size instanceof CTypeIdExpression id
          && id.getOperator() == CTypeIdExpression.TypeIdOperator.SIZEOF) {
        return id.getType();
      }
      if (size instanceof CUnaryExpression unary
          && unary.getOperator() == CUnaryExpression.UnaryOperator.SIZEOF) {
        return unary.getOperand().getExpressionType();
      }
    }
    throw new UnsupportedMemory("malloc requires sizeof a supported object type");
  }

  List<Initialization> initializers(ObjectLayout object, @Nullable CInitializer initializer)
      throws UnsupportedMemory {
    List<Initialization> result = new ArrayList<>();
    initialize(object.name(), object.base(), object.type(), initializer, result);
    return List.copyOf(result);
  }

  private void initialize(
      String name,
      BigInteger address,
      CType type,
      @Nullable CInitializer initializer,
      List<Initialization> result)
      throws UnsupportedMemory {
    if (type.getCanonicalType() instanceof CCompositeType composite) {
      checkStruct(composite);
      if (initializer != null && !(initializer instanceof CInitializerList)) {
        throw new UnsupportedMemory("struct copy/designated initializer");
      }
      var values =
          initializer instanceof CInitializerList list
              ? list.getInitializers()
              : List.<CInitializer>of();
      // Resolve designators before walking the layout. After .field = x a positional
      // initializer resumes at the next member. Omitted static fields are zero-filled.
      var members = composite.getMembers();
      Map<Integer, CInitializer> byIndex = new LinkedHashMap<>();
      int cursor = 0;
      for (CInitializer value : values) {
        if (value instanceof CDesignatedInitializer designated) {
          if (designated.getDesignators().size() != 1
              || !(designated.getDesignators().get(0) instanceof CFieldDesignator field)) {
            throw new UnsupportedMemory("nested or array designator");
          }
          cursor = 0;
          while (cursor < members.size()
              && !field.getFieldName().equals(members.get(cursor).getName())) {
            cursor++;
          }
          if (cursor == members.size()) {
            throw new UnsupportedMemory("unknown designated field " + field.getFieldName());
          }
          value = designated.getRightHandSide();
        }
        if (cursor >= members.size()) {
          throw new UnsupportedMemory("excess aggregate initializers");
        }
        byIndex.put(cursor++, value);
      }
      int i = 0;
      for (var field : members) {
        initialize(
            name + "." + field.getName(),
            address.add(fieldOffset(composite, field.getName())),
            field.getType(),
            byIndex.get(i),
            result);
        i++;
      }
    } else {
      List<Cell> scalar = new ArrayList<>();
      flatten(name, address, type, scalar);
      // Scalar brace initialization is legal C as well.
      if (initializer instanceof CInitializerList list && list.getInitializers().size() == 1) {
        initializer = list.getInitializers().get(0);
      }
      if (initializer != null && !(initializer instanceof CInitializerExpression)) {
        throw new UnsupportedMemory("designated initializer");
      }
      result.add(
          new Initialization(
              scalar.get(0),
              initializer instanceof CInitializerExpression expression
                  ? expression.getExpression()
                  : null));
    }
  }
}

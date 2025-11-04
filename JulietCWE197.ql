/**
 * @name CWE-197: Numeric Truncation (Juliet-specific)
 * @description Detects integer truncation to char or short without proper validation
 * @kind problem
 * @id cpp/juliet-numeric-truncation
 * @problem.severity warning
 * @security-severity 8.1
 * @precision medium
 * @tags security
 *       external/cwe/cwe-197
 */

import cpp
import semmle.code.cpp.dataflow.new.DataFlow
import semmle.code.cpp.dataflow.new.TaintTracking
import semmle.code.cpp.security.FlowSources as FS

/**
 * Helper: Check if expression text contains MAX macro
 */
predicate isMaxMacroExpression(Expr expr) {
  expr.toString().matches("%CHAR_MAX%") or
  expr.toString().matches("%SHRT_MAX%") or
  expr.toString().matches("%UCHAR_MAX%") or
  expr.toString().matches("%USHRT_MAX%")
}

/**
 * Helper: Check if expression is a Juliet constant sanitizer
 */
predicate isJulietConstantSanitizer(Expr expr) {
  // Direct constant literal
  expr instanceof Literal
  or
  // Expression that comes from MAX macro (via string matching)
  isMaxMacroExpression(expr)
  or
  // Arithmetic expression where one operand is from MAX macro
  exists(BinaryArithmeticOperation binOp |
    binOp = expr and
    (
      isMaxMacroExpression(binOp.getLeftOperand()) or
      isMaxMacroExpression(binOp.getRightOperand())
    ) and
    (
      binOp.getLeftOperand() instanceof Literal or
      binOp.getRightOperand() instanceof Literal
    )
  )
}

/**
 * Helper: Check if variable assigned safe constant
 */
predicate variableAssignedSafeConstant(Variable v) {
  exists(AssignExpr assign |
    assign.getLValue().(VariableAccess).getTarget() = v and
    isJulietConstantSanitizer(assign.getRValue())
  )
}

predicate isSource(FS::FlowSource source, string sourceType) { 
  sourceType = source.getSourceType() 
}

predicate isSink(DataFlow::Node sink, string kind) {
  exists(Cast cast |
    // Destination: char or short
    (
      cast.getType().getName() = "char" or
      cast.getType().getName() = "short" or
      cast.getType().getName() = "signed char" or
      cast.getType().getName() = "unsigned char" or
      cast.getType().getName() = "signed short" or
      cast.getType().getName() = "unsigned short"
    ) and
    // Source: int or long
    (
      cast.getExpr().getType().getName() = "int" or
      cast.getExpr().getType().getName() = "long" or
      cast.getExpr().getType().getName() = "signed int" or
      cast.getExpr().getType().getName() = "unsigned int" or
      cast.getExpr().getType().getName() = "signed long" or
      cast.getExpr().getType().getName() = "unsigned long"
    ) and
    sink.asExpr() = cast.getExpr() and
    kind = "be truncated to " + cast.getType().toString()
  )
}

module Config implements DataFlow::ConfigSig {
  predicate isSource(DataFlow::Node source) { isSource(source, _) }
  
  predicate isSink(DataFlow::Node sink) { isSink(sink, _) }
  
  predicate isBarrier(DataFlow::Node node) {
    exists(Variable v |
      node.asExpr().(VariableAccess).getTarget() = v and
      variableAssignedSafeConstant(v)
    )
    or
    isJulietConstantSanitizer(node.asExpr())
  }

predicate isAdditionalFlowStep(DataFlow::Node node1, DataFlow::Node node2) {
  // Tracks flow through pointer dereference assignments
  exists(AssignExpr assign |
    assign.getLValue() instanceof PointerDereferenceExpr and
    assign.getRValue() = node1.asExpr() and
    node2.asExpr() = assign.getLValue()
  )
  or
  // Tracks flow when two different pointers point to the same variable (aliased pointers)
  exists(Variable underlyingVar, Variable ptr1, Variable ptr2 |
    // ptr1 and ptr2 both point to underlyingVar
    ptr1.getAnAssignedValue().(AddressOfExpr).getOperand().(VariableAccess).getTarget() = underlyingVar and
    ptr2.getAnAssignedValue().(AddressOfExpr).getOperand().(VariableAccess).getTarget() = underlyingVar and
    // node1: write through ptr1
    exists(AssignExpr write |
      write.getLValue().(PointerDereferenceExpr).getOperand().(VariableAccess).getTarget() = ptr1 and
      write.getRValue() = node1.asExpr()
    ) and
    // node2: read through ptr2  
    exists(PointerDereferenceExpr read |
      read.getOperand().(VariableAccess).getTarget() = ptr2 and
      node2.asExpr() = read
    )
  )
    or
  // Tracks flow through C++ reference initialization
  exists(Variable ref, Initializer init |
    ref.getType() instanceof ReferenceType and
    init = ref.getInitializer() and
    init.getExpr() = node1.asExpr() and
    node2.asExpr().(VariableAccess).getTarget() = ref
  )
}

  predicate observeDiffInformedIncrementalMode() { any() }
}

module Flow = TaintTracking::Global<Config>;

from DataFlow::Node source, DataFlow::Node sink, string kind, string sourceType
where
  Flow::flow(source, sink) and
  isSource(source, sourceType) and
  isSink(sink, kind)
select sink, "$@ flows to an expression which might " + kind + ".", source, sourceType
/**
 * @name CWE-222: Truncation of Security-Relevant Information
 * @description Security-relevant data is truncated before being used in authentication
 * @kind problem
 * @id cpp/juliet-security-info-truncation
 * @problem.severity error
 * @security-severity 7.5
 * @precision high
 * @tags security
 *       external/cwe/cwe-222
 */

import cpp

predicate isSecurityRelevantVariable(Variable v) {
  v.getName().toLowerCase().matches("%username%") or
  v.getName().toLowerCase().matches("%user%") or
  v.getName().toLowerCase().matches("%account%") or
  v.getName().toLowerCase().matches("%login%")
}

predicate isAuthFunction(Function f) {
  f.getName() in ["LogonUserA", "LogonUserW", "LogonUser", "LogonUserExA", "LogonUserExW"]
}

from 
  Variable sourceVar,
  Variable truncatedVar,
  FunctionCall memcpyCall,
  FunctionCall authCall,
  Function func
where
  // Source variable is security-relevant
  isSecurityRelevantVariable(sourceVar) and
  
  // Both variables are local variables declared in the same function
  sourceVar.(LocalVariable).getFunction() = func and
  truncatedVar.(LocalVariable).getFunction() = func and
  
  // Both variables are arrays
  sourceVar.getType() instanceof ArrayType and
  truncatedVar.getType() instanceof ArrayType and
  
  // Truncated is smaller than source
  truncatedVar.getType().(ArrayType).getArraySize() < 
    sourceVar.getType().(ArrayType).getArraySize() and
  
  // There's some expression (likely memcpy) that references both variables
  exists(VariableAccess srcAccess, VariableAccess destAccess |
    srcAccess.getTarget() = sourceVar and
    destAccess.getTarget() = truncatedVar and
    srcAccess.getEnclosingFunction() = func and
    destAccess.getEnclosingFunction() = func and
    memcpyCall = srcAccess.getParent*() and
    memcpyCall = destAccess.getParent*()
  ) and
  
  // Authentication call uses truncated variable
  authCall.getEnclosingFunction() = func and
  isAuthFunction(authCall.getTarget()) and
  authCall.getAnArgument().(VariableAccess).getTarget() = truncatedVar

select authCall,
  "Authentication uses truncated username: " +
  sourceVar.getName() + "[" + sourceVar.getType().(ArrayType).getArraySize() + "] -> " +
  truncatedVar.getName() + "[" + truncatedVar.getType().(ArrayType).getArraySize() + "]"
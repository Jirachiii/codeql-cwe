/**
 * @name CWE-252: Unchecked Return Value
 * @description Function return values that can indicate errors should be checked
 * @kind problem
 * @id cpp/unchecked-return-value-simple
 * @problem.severity warning
 * @security-severity 7.5
 * @precision medium
 * @tags security
 *       external/cwe/cwe-252
 */

import cpp

class IOFunction extends Function {
  IOFunction() {
    this.hasGlobalOrStdName([
      "fgets", "fprintf", "fputc", "fputs", "fread", 
      "fscanf", "fwrite", "putc", "putchar", "puts",
      "remove", "rename", "scanf", "snprintf", "sscanf",
      "fgetws", "fwprintf", "fputwc", "fputws", "fwscanf"
    ])
  }
}

from FunctionCall call
where
  call.getTarget() instanceof IOFunction and
  // Return value is not used
  not exists(call.getParent().(Expr)) and
  // It's an expression statement (standalone call)
  call.getParent() instanceof ExprStmt
select call,
  "Return value of " + call.getTarget().getName() + 
  "() should be checked to handle potential errors."
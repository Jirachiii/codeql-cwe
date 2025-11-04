/**
 * @name CWE-253: Incorrect Check of Function Return Value
 * @description Function return values are checked incorrectly
 * @kind problem
 * @id cpp/incorrect-return-check
 * @problem.severity error
 * @security-severity 7.8
 * @precision high
 * @tags security
 *       external/cwe/cwe-253
 */

import cpp

/**
 * Holds if this is an incorrect check for an EOF-returning function
 */
predicate incorrectEOFCheck(FunctionCall call, ComparisonOperation cmp) {
  // Functions that return EOF on error
  call.getTarget().hasGlobalOrStdName([
    "fscanf", "scanf", "sscanf", "fwscanf",
    "fprintf", "fwprintf", "snprintf",
    "fputc", "fputs", "fputwc", "fputws",
    "putc", "putchar", "puts", "fclose", "fflush"
  ]) and
  
  // The function call appears in a comparison
  cmp.getAnOperand() = call and
  
  // The comparison is incorrect
  (
    // Checking == 0 (wrong! should check == EOF or < 0)
    (
      cmp instanceof EQExpr and
      cmp.getAnOperand().getValue() = "0"
    )
    or
    // Checking != 0 (wrong! should check != EOF or >= 0)
    (
      cmp instanceof NEExpr and
      cmp.getAnOperand().getValue() = "0"
    )
    or
    // Checking > 0 (wrong for error detection)
    (
      cmp instanceof GTExpr and
      cmp.getAnOperand().getValue() = "0"
    )
  )
}

/**
 * Holds if this is an incorrect check for a NULL-returning function
 */
predicate incorrectNullCheck(FunctionCall call, ComparisonOperation cmp) {
  // Functions that return NULL on error
  call.getTarget().hasGlobalOrStdName([
    "fgets", "fgetws", "fopen", "malloc", "calloc", "realloc"
  ]) and
  
  // The function call appears in a comparison
  cmp.getAnOperand() = call and
  
  // The comparison is incorrect
  (
    // Checking < 0 or > 0 (wrong! pointers should check == NULL)
    (
      (cmp instanceof LTExpr or cmp instanceof GTExpr or 
       cmp instanceof LEExpr or cmp instanceof GEExpr) and
      cmp.getAnOperand().getValue() = "0"
    )
    or
    // Checking == EOF (wrong! should check == NULL)
    exists(MacroInvocation macro |
      macro.getMacroName() = "EOF" and
      cmp.getAnOperand() = macro.getExpr()
    )
  )
}

/**
 * Holds if this is an incorrect check for remove/rename
 */
predicate incorrectRemoveRenameCheck(FunctionCall call, ComparisonOperation cmp) {
  // Functions that return non-zero on error
  call.getTarget().hasGlobalOrStdName(["remove", "rename"]) and
  
  // The function call appears in a comparison
  cmp.getAnOperand() = call and
  
  // The comparison is incorrect
  (
    // Checking < 0 (wrong! should check != 0)
    (
      cmp instanceof LTExpr and
      cmp.getAnOperand().getValue() = "0"
    )
    or
    // Checking == -1 (wrong! should check != 0)
    (
      cmp instanceof EQExpr and
      cmp.getAnOperand().getValue() = "-1"
    )
  )
}

from FunctionCall call, ComparisonOperation cmp, string message
where
  (
    incorrectEOFCheck(call, cmp) and
    message = "Incorrect check for " + call.getTarget().getName() + 
              "() return value. Should check '< 0' or '== EOF', not '== 0' or '> 0'."
  )
  or
  (
    incorrectNullCheck(call, cmp) and
    message = "Incorrect check for " + call.getTarget().getName() + 
              "() return value. Should check '== NULL' or '!= NULL', not numeric comparison."
  )
  or
  (
    incorrectRemoveRenameCheck(call, cmp) and
    message = "Incorrect check for " + call.getTarget().getName() + 
              "() return value. Should check '!= 0', not '< 0' or '== -1'."
  )

select cmp, message, call, "function call"
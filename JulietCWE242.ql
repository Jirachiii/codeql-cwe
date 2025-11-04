/**
 * @name CWE-242: Use of Inherently Dangerous Function
 * @description Using gets() is inherently dangerous and can lead to buffer overflows
 * @kind problem
 * @id cpp/use-of-gets
 * @problem.severity error
 * @security-severity 9.8
 * @precision high
 * @tags security
 *       external/cwe/cwe-242
 *       external/cwe/cwe-120
 */

import cpp

/**
 * The dangerous gets() function
 */
class GetsFunction extends Function {
  GetsFunction() {
    this.hasGlobalOrStdName("gets")
  }
}

from FunctionCall call, GetsFunction getsFunc
where
  call.getTarget() = getsFunc
select call,
  "Use of dangerous function 'gets()'. This function cannot check buffer boundaries and always leads to buffer overflow vulnerabilities. Use 'fgets()' instead."
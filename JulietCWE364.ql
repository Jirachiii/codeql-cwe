/**
 * @name CWE-364: Signal Handler Race Condition
 * @description Detects non-atomic operations on shared data between signal handlers
 *              and main code without proper signal blocking protection.
 * @kind problem
 * @problem.severity warning
 * @precision high
 * @id cpp/signal-handler-race-condition
 * @tags security
 *       external/cwe/cwe-364
 *       correctness
 *       concurrency
 */

import cpp

/**
 * A call to signal() function
 */
class SignalCall extends FunctionCall {
  SignalCall() {
    this.getTarget().hasGlobalOrStdName("signal")
  }

  /**
   * Gets the signal handler function if this registers a handler
   */
  Function getHandlerFunction() {
    exists(FunctionAccess fa |
      fa = this.getArgument(1) and
      result = fa.getTarget()
    )
  }

  /**
   * Checks if this call disables the signal (sets to SIG_DFL or SIG_IGN)
   */
  predicate disablesSignal() {
    exists(MacroInvocation mi |
      mi.getExpr() = this.getArgument(1) and
      (mi.getMacroName() = "SIG_DFL" or mi.getMacroName() = "SIG_IGN")
    )
  }

  /**
   * Gets the signal type (first argument)
   */
  Expr getSignalType() {
    result = this.getArgument(0)
  }
}

/**
 * A signal registration that enables a handler
 */
class SignalRegistration extends SignalCall {
  SignalRegistration() {
    exists(this.getHandlerFunction()) and
    not this.disablesSignal()
  }
}

/**
 * A global or static variable that might be shared with signal handlers
 */
class PotentiallySharedVariable extends Variable {
  PotentiallySharedVariable() {
    this instanceof GlobalVariable or 
    this instanceof StaticLocalVariable
  }
}

/**
 * Checks if a variable is accessed in a signal handler
 */
predicate accessedInSignalHandler(Variable v, Function handler) {
  exists(VariableAccess va |
    va.getTarget() = v and
    va.getEnclosingFunction() = handler and
    exists(SignalRegistration sr | sr.getHandlerFunction() = handler)
  )
}

/**
 * A free() call on a potentially shared variable
 */
class FreeCallOnShared extends FunctionCall {
  Variable sharedVar;

  FreeCallOnShared() {
    this.getTarget().hasGlobalName("free") and
    exists(VariableAccess va |
      va = this.getArgument(0) and
      va.getTarget() = sharedVar and
      sharedVar instanceof PotentiallySharedVariable
    )
  }

  Variable getSharedVariable() { result = sharedVar }
}

/**
 * Checks if an operation is protected by signal disable/enable
 */
predicate isProtectedBySignalBlock(Expr operation, SignalRegistration registration) {
  exists(SignalCall disableCall, SignalCall enableCall, Function f |
    f = operation.getEnclosingFunction() and
    disableCall.getEnclosingFunction() = f and
    enableCall.getEnclosingFunction() = f and
    
    // Disable call sets to SIG_DFL
    disableCall.disablesSignal() and
    
    // Enable call restores the handler
    enableCall.getHandlerFunction() = registration.getHandlerFunction() and
    
    // Signal types should match (using string comparison for safety)
    disableCall.getSignalType().toString() = registration.getSignalType().toString() and
    enableCall.getSignalType().toString() = registration.getSignalType().toString() and
    
    // Operation is between disable and enable (by line number)
    disableCall.getLocation().getEndLine() < operation.getLocation().getStartLine() and
    operation.getLocation().getEndLine() < enableCall.getLocation().getStartLine()
  )
}

/**
 * Finds vulnerable free() operations on shared variables
 * We only report free() calls to avoid duplicate alerts for the same race condition
 */
predicate isVulnerableFreeOperation(FreeCallOnShared freeCall, Variable sharedVar) {
  exists(SignalRegistration registration, Function handler |
    // The variable is accessed in a signal handler
    accessedInSignalHandler(sharedVar, handler) and
    
    // There's a registration for that handler
    registration.getHandlerFunction() = handler and
    
    // The free call is on the shared variable
    freeCall.getSharedVariable() = sharedVar and
    
    // The registration occurs before the operation
    registration.getLocation().getEndLine() <= freeCall.getLocation().getStartLine() and
    
    // The operation and registration are in the same function
    registration.getEnclosingFunction() = freeCall.getEnclosingFunction() and
    
    // The operation is not in the signal handler itself
    not freeCall.getEnclosingFunction() = handler and
    
    // The operation is not protected by signal disable/enable
    not isProtectedBySignalBlock(freeCall, registration)
  )
}

from FreeCallOnShared freeCall, Variable sharedVar
where isVulnerableFreeOperation(freeCall, sharedVar)
select freeCall,
  "Non-atomic free() on shared variable $@ accessed by signal handler, creating a race condition (CWE-364).",
  sharedVar, sharedVar.getName()
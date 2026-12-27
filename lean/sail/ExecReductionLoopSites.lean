import Execution.Audit
import RegScript.ReleaseReduction

/-! The reduction switch selects six entry points. Each loop first
  selects its right byte and then reads the left byte. The maximum
  loop keeps its running result in a7 instead of a4. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

open ReleaseReduction

def entry : Mode → Nat
  | .l1 => 70
  | .l0 => 547
  | .l2sq => 508
  | .linf => 526
  | .dot => 493
  | .hamming => 563

def head : Mode → Nat
  | .l1 => 391
  | .l0 => 559
  | .l2sq => 519
  | .linf => 535
  | .dot => 504
  | .hamming => 584

def body : Mode → Nat
  | .l1 => 394
  | .l0 => 552
  | .l2sq => 522
  | .linf => 538
  | .dot => 498
  | .hamming => 568

def accumulator (mode : Mode) := if mode = .linf then 17 else 14
def operand (mode : Mode) := if mode = .linf then 14 else 17

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop

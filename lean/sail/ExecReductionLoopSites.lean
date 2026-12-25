import Execution.Audit
import RegScript.ReleaseReduction

/-! The reduction switch selects six entry points. Each loop first
  selects its right byte and then reads the left byte. The maximum
  loop keeps its running result in a7 instead of a4. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

open ReleaseReduction

def entry : Mode → Nat
  | .l1 => 72
  | .l0 => 767
  | .l2sq => 728
  | .linf => 746
  | .dot => 713
  | .hamming => 783

def head : Mode → Nat
  | .l1 => 557
  | .l0 => 779
  | .l2sq => 739
  | .linf => 755
  | .dot => 724
  | .hamming => 804

def body : Mode → Nat
  | .l1 => 560
  | .l0 => 772
  | .l2sq => 742
  | .linf => 758
  | .dot => 718
  | .hamming => 788

def accumulator (mode : Mode) := if mode = .linf then 17 else 14
def operand (mode : Mode) := if mode = .linf then 14 else 17

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop

import Verifier

/-! Count differing bits in parallel within a byte. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def count (op : Alu) (a : Nat) :=
  let b := op.subWord a (op.mask (op.right a 1) 85)
  let c := op.plus (op.mask (op.right b 2) 51) (op.mask b 51)
  op.mask (op.plus (op.right c 4) c) 15

def pop (op : Alu) (x y : Nat) := count op (op.xor y x)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop

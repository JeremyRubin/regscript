import ExecPolicyLoad32Write
import VerifierExecPolicy

/-! Check the upper word slot and common writer transfer. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_load32_writer : PolicyOp.Load32.Writer code 6361 := by
  intro w
  unfold PolicyOp.Arith.diffRegs
  rw [put_same (rfl : w 10 = w 10)]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

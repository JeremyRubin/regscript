import ExecPolicyLoad32Write
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Check the upper word slot and common writer transfer. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_load32_writer : PolicyOp.Load32.Writer code 5693 := by
  intro w
  simp only [Indexed.replay_eq] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

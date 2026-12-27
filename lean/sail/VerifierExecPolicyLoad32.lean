import ExecPolicyLoad32Code
import VerifierExecPolicy

/-! Bind the LOAD32 debit, stream read and conversion to rs_policy_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_load32_code : PolicyOp.Load32.Code code 4778 2216 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by decide +kernel,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

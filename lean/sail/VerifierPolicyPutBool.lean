import ExecPolicyPutBoolCode
import VerifierExecPolicy

/-! Bind the packed Boolean stores and call target to the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_put_bool : PolicyOp.PutBool.Code code 5813 3006 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, by decide, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

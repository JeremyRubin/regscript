import ExecPolicyWriteWordCode
import VerifierExecPolicy

/-! Bind the eight-byte word stores and call target to the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_write_word : PolicyOp.WriteWord.Code code 6337 4027 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, by decide, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

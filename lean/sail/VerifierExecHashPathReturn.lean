import ExecHashPathReturn
import VerifierLeaf

/-! Bind the PATH result reload and the wrapping counter updates. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_return : HashOp.PathReturnCode code 5908 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

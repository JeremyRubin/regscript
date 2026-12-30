import ExecHashHeader
import VerifierLeaf

/-! Bind the packed HASH header and segment-list call to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_header : HashOp.HeaderCode code 6123 2320 3560 := by
  exact ⟨fun _ => rfl, fun _ _ => rfl, ⟨fun _ _ => rfl, rfl⟩, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

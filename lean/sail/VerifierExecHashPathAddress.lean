import ExecHashPathAddress
import VerifierLeaf

/-! Bind both PATH serialization loops to the linked release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_address : HashOp.PathAddressCode code 7722 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

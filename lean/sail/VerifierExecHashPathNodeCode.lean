import ExecHashPathNodeCode
import VerifierLeaf

/-! Bind PATH's address capacity check and its node and sibling calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_node : HashOp.PathNodeCode code 5908 3281 2216 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, ⟨fun _ => rfl⟩, fun _ => rfl,
    fun _ _ => rfl, rfl, ⟨fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, rfl, ⟨fun _ => rfl⟩⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

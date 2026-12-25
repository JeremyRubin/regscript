import ExecHashSelect
import VerifierLeaf

/-! Bind all three dispatch branches and their first reader calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_select : HashOp.SelectCode code 7722 3216 4423 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ _ => rfl, rfl⟩⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

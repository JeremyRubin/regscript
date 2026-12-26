import ExecHashPathRead
import VerifierLeaf

/-! Bind the PATH address operands, index loop and three immediate bytes. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_read : HashOp.PathReadCode code 5908 2234 3450 := by
  exact ⟨⟨fun _ => rfl⟩, ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ => rfl⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ => rfl⟩,
    ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ => rfl⟩,
    ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ => rfl⟩⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

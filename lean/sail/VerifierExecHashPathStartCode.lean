import ExecHashPathStartCode
import VerifierLeaf

/-! Bind the PATH descriptor setup, debit and leaf decision. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_start : HashOp.PathStartCode code 7722 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

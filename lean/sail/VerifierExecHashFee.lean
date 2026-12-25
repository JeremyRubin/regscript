import ExecHashFee
import VerifierLeaf

/-! Bind the HASH vector fee test and both work receipt stores. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_fee : HashOp.FeeCode code 7722 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

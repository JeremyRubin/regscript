import ExecHashVectorCall
import VerifierLeaf

/-! Bind the vector HASH callback and its return to the linked RV64 release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_vector_call : HashOp.VectorCallCode code 7722 4027 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

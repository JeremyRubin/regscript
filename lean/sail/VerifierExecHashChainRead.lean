import ExecHashChainRead
import VerifierLeaf

/-! Bind CHAIN's operand and byte reads, index loop and segment call. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_chain_read : HashOp.ChainReadCode code 7722 3216 4423 4722 := by
  exact ⟨⟨fun _ => rfl⟩, ⟨fun _ _ => rfl, rfl⟩,
    ⟨fun _ => rfl⟩, ⟨fun _ _ => rfl, rfl⟩,
    ⟨fun _ => rfl⟩, ⟨fun _ _ => rfl, rfl⟩, ⟨fun _ => rfl⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => rfl, rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

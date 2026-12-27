import ExecHashChainReturn
import VerifierLeaf

/-! Bind both CHAIN return branches and the shared counter stores. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_chain_return : HashOp.ChainReturnCode code 5908 := by
  exact ⟨⟨fun _ => rfl⟩, fun _ => rfl, ⟨fun _ => rfl⟩, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

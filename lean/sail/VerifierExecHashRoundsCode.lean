import ExecHashRoundsCode
import VerifierLeaf

/-! Bind the digest call, copy and iteration step of the internal CHAIN loop. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_rounds_code : HashOp.Rounds.LoopCode code 6376 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    rfl, fun _ _ => rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

import WalkExecAllBaseTail
import VerifierExecBaseByte

/-! Check the linked rs_base_op tails into rs_hash_op and rs_packed_slice. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem baseTails : BaseTails code 5192 7722 4964 := by
  exact ⟨⟨fun _ _ => rfl, by decide +kernel⟩, fun _ _ => rfl, fun _ _ => rfl,
    ⟨fun _ _ => rfl, by decide +kernel⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

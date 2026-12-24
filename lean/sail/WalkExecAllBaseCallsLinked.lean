import WalkExecAllBaseCalls
import VerifierExecBaseByte

/-! Bind the base operand, segment and source calls to the release image. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem baseCalls : BaseCalls code 5192 4423 4722 4268 := by
  exact ⟨⟨fun _ _ => rfl, by decide +kernel⟩, fun _ _ => rfl, fun _ _ => rfl,
    ⟨fun _ _ => rfl, by decide +kernel⟩, fun _ _ => rfl, by decide +kernel,
    fun _ _ => rfl, by decide +kernel⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

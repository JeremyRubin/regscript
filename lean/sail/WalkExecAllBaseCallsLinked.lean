import ExecBaseCalls
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind the base operand, segment and source calls to the release image. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

theorem baseCalls : BaseCalls code 4169 3552 3564 3383 := by
  exact ⟨⟨by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl⟩, by rw [Indexed.replay_eq]; intros; rfl,
    ⟨by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl⟩, by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl,
    by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

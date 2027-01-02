import ExecBaseCalls
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind the base byte, segment and source calls to the release image. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

theorem baseCalls : BaseCalls code 4483 2548 3776 3595 := by
  exact ⟨⟨by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl⟩, by rw [Indexed.replay_eq]; intros; rfl,
    ⟨by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl⟩, by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl,
    by rw [Indexed.replay_eq]; intros; rfl, by rw [Indexed.direct_eq]; rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

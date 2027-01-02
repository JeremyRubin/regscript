import WalkExecStringCode
import VerifierWalkBase

/-! Bind the string debit, writer call and result branch to rs_walk_step. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem exec_string : StringCode code walkStart 3320 := by
  constructor
  · rw [Indexed.replay_eq]; intros; rfl
  · rw [Indexed.replay_eq]; intros; rfl
  · rw [Indexed.direct_eq]; rfl
  · rw [Indexed.replay_eq]; intros; rfl
  · rw [Indexed.replay_eq]; intros; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

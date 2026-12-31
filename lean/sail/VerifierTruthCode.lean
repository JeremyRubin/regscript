import VerifierWalkIf
import WalkTruthCode

/-! Bind the execution-only IF paths to the inlined walker instructions. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_truth : WalkBatch.Conditional.TruthCode code walkStart 3383 := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · decide +kernel
  all_goals intros; rw [Indexed.replay_eq]; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

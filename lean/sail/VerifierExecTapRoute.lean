import ExecTapRoute
import RegScript.RV.Verifier.Indexed

/-! Bind both ends of the nested TAPBRANCH call to the current image. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

set_option maxRecDepth 65536 in
theorem tapbranch_route : ExtensionOp.Tap.Route code 7326 7969 := by
  constructor
  · intros; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intros; rw [Indexed.replay_eq]; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

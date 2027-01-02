import VerifierExtended
import VerifierWalkBase
import WalkExecBaseCall

/-! Check the execution-mode call to rs_base_op and the jump
  from its return address against the release image. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_base : BaseCode text walkStart 4483 := by
  refine ⟨walk_scan_exit, walk_operand_switch.mode, ?_, ?_, ?_, unary_code,
    unary_scan_code.flags, ?_, ?_, ?_⟩
  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl

  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

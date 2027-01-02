import WalkExecConstantTag
import VerifierWalkConstant
import VerifierExtended

/-! Literal constants use the direct policy call at offset 415.
  Assigned IDs instead fall through the bound check to the debit. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_constant : ConstantCode text walkStart 5693 := by
  refine ⟨unary_code, ⟨_, _, walk_constant⟩, ?_, ?_, ?_⟩
  all_goals rw [show loadLinked text 0 = code from rfl]
  · rw [Indexed.replay_eq]; intros; rfl
  · rw [Indexed.direct_eq]; rfl
  · rw [Indexed.replay_eq]; intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

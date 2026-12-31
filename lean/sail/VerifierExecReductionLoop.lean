import VerifierExecReductionL1

/-! Check scalar and vector branches against the linked base switch. -/
namespace RegScript.RV64.SailProof

open Verifier BaseOp.ReductionLoop

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem reduction_control : Control code 4169 := by
  constructor
  all_goals rw [Indexed.replay_eq]
  · intro k op w; cases k <;> rfl
  · intro k b op w; cases k <;> cases b <;> rfl
  · intro op w; rfl
  · intro k b op w; cases k <;> cases b <;> rfl
  · intro k b w; cases k <;> cases b <;> rfl
  intro k b op w; cases k <;> cases b <;> rfl

theorem reduction_arithmetic : Arithmetic code 4169 := by
  constructor
  all_goals rw [Indexed.replay_eq]
  intro k other b op w
  cases k <;> cases b <;> first | contradiction | rfl

theorem reduction_maximum : Maximum code 4169 := by
  constructor <;> rw [Indexed.replay_eq] <;> intro b op w <;> cases b <;> rfl

theorem reduction_loop_code : BaseOp.ReductionLoop.Code code 4169 :=
  ⟨⟨reduction_control, reduction_arithmetic, reduction_maximum⟩, reduction_l1⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

import RegScript.RV.Verifier.Indexed
import ExecHashRoundsFrame

/-! Check the linked frame and descriptor setup for digest_chain. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem rounds_exit : Link.Epilogue code (7149+53) 128 HashOp.Rounds.slots := by
  unfold Link.Epilogue
  intros; simp only [Indexed.replay_eq]; rfl

theorem hash_rounds_layout : HashOp.Rounds.Layout code 7149 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rounds_exit⟩
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

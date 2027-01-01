import RegScript.RV.Verifier.Indexed
import ExecHashFrame

/-! The linked hash dispatcher and its two exits use the same spill layout. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_layout : HashOp.Layout code 6631 := by
  refine ⟨?_, ?_, ?_⟩
  case refine_3 => unfold Link.Epilogue; intros; simp only [Indexed.replay_eq]; rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

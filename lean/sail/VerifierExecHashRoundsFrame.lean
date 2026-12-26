import ExecHashRoundsFrame
import VerifierLeaf

/-! Check the linked frame and descriptor setup for digest_chain. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem rounds_exit : Link.Epilogue code (6376+53) 128 HashOp.Rounds.slots := by
  exact fun _ _ => rfl

theorem hash_rounds_layout : HashOp.Rounds.Layout code 6376 := by
  refine ⟨?_, ?_, ?_, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rounds_exit⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

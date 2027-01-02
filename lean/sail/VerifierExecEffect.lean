import VerifierExecPolicy
import VerifierBankLayout
import WalkExecReadStep

/-! Bind the walker's execution-mode dispatch into rs_policy_op. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_effect : EffectCode text rodata dataAddress walkStart 5342 := by
  refine ⟨walk_effect.code, walk_effect.table, walk_scan_exit, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [show loadLinked text 0 = code from rfl]
  · rw [Indexed.replay_eq]; intros; rfl
  · rw [Indexed.direct_eq]; rfl
  all_goals rw [Indexed.replay_eq]; intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

import VerifierExecPolicy
import VerifierBankLayout
import WalkExecReservedRun

/-! Bind the walker's execution-mode dispatch into rs_policy_op. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_effect : EffectCode text rodata dataAddress walkStart 6361 := by
  refine ⟨walk_effect.code, walk_effect.table, walk_scan_exit, ?_, by decide +kernel, ?_⟩
  · intro op w; rfl
  · intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

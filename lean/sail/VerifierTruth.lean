import VerifierWalkIf
import VerifierSource
import VerifierSourceData
import WalkTruthHandler

/-! Bind the execution-only branch helper to its source call and returns. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_truth : WalkBatch.Conditional.TruthCode code walkStart 4268 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · decide +kernel
  all_goals intros; rfl

set_option maxRecDepth 65536 in
theorem exec_if : WalkBatch.Conditional.Execution text walkStart baseSite.byte 3285 4268 :=
  ⟨walk_if, if_truth, source_code⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

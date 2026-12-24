import VerifierPreflight
import WalkLayoutDefaultCode

/-! Linked header and bank setup in run_deque_program. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_end : WalkBatch.Preflight.BankEnd code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_implicit : WalkBatch.Preflight.ImplicitBank code routineScanSite :=
  ⟨by intro op w; rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

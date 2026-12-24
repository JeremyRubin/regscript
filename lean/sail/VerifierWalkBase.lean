import VerifierWalk
import WalkScanExit

/-! Link the base operand paths of walk_step to the release scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinary_base_call : WalkBatch.BaseCall code (walkStart+192) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_base_call : WalkBatch.BaseCall code (walkStart+459) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_scan_exit : WalkBatch.ScanExit text walkStart := by
  refine ⟨walk_packed.image, walk_resume, walk_pop, ?_, ?_, ?_, ?_⟩
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

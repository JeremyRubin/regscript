import VerifierWalkConstant
import WalkIfScan

/-! Bind the packed IF paths through the scan-mode return. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_prefix : WalkBatch.Conditional.Prefix code walkStart baseSite.byte 2303 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_entry : WalkBatch.Conditional.Entry code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_if : WalkBatch.Conditional.Reader text walkStart baseSite.byte 2303 :=
  ⟨if_prefix, if_entry, base_scan.byte, walk_constant.leaf, walk_scan_exit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

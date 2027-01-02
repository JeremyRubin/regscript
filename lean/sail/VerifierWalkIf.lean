import VerifierWalkConstant
import WalkIfScan

/-! Bind the packed IF paths through the scan-mode return. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_prefix : WalkBatch.Conditional.Prefix code walkStart baseSite.byte 2414 := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · exact ⟨by intro op w; rw [Indexed.replay_eq]; rfl,
      by rw [Indexed.direct_eq]; rfl, by intro w; rw [Indexed.replay_eq]; rfl⟩
  · exact ⟨by intro op w; rw [Indexed.replay_eq]; rfl,
      by rw [Indexed.direct_eq]; rfl, by intro w; rw [Indexed.replay_eq]; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_entry : WalkBatch.Conditional.Entry code walkStart := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

theorem walk_if : WalkBatch.Conditional.Reader text walkStart baseSite.byte 2414 :=
  ⟨if_prefix, if_entry, base_scan.byte, walk_constant.leaf, walk_scan_exit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

import VerifierWalkSwitch
import WalkReduction
import WalkEqualScan
import WalkHashScan

/-! Link the base operand paths of rs_walk_step to the release scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_take : WalkBatch.TailTake text walkStart baseSite.take := by
  refine ⟨walk_scan_exit, base_scan.take, ?_, ?_⟩
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_digits : WalkBatch.Digits text walkStart baseSite.take :=
  ⟨walk_take, fun _ _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_reduction :
    WalkBatch.Reduction text walkStart baseSite.byte baseSite.take := by
  refine ⟨base_scan.byte, base_scan.take, walk_scan_exit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_equal : WalkBatch.Equality.Reader text walkStart (walkStart+684)
    baseSite.byte baseSite.take := by
  refine ⟨?_, base_scan.byte, base_scan.take, walk_scan_exit⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_hash : WalkBatch.Hash.Reader text walkStart (walkStart+533)
    baseSite.byte baseSite.take := by
  refine ⟨?_, base_scan.byte, walk_take⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

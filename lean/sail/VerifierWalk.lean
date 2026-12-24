import VerifierBatch
import WalkReturn

/-! Instantiate the packed header paths at the release walk_step. -/
namespace RegScript.RV64.SailProof

open Verifier

def walkStart : Nat := 1744

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_batch_branch : WalkBatch.Branch code walkStart batchId := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_pop : Link.Epilogue code (walkStart+161) 80 WalkBatch.slots := by
  intro op w
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

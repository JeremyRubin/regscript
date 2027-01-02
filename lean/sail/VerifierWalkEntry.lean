import VerifierBatch
import WalkScan
import RegScript.RV.Verifier.Indexed
/-! Bind the header, first jump table and batch branch to rs_walk_step. -/
namespace RegScript.RV64.SailProof

open Verifier

def walkStart : Nat := 1340

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_batch_branch : WalkBatch.Branch code walkStart batchId := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_pop : Link.Epilogue code (walkStart+170) 112 WalkBatch.slots := by
  intro op w
  rw [Indexed.replay_eq]
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_dispatch : WalkBatch.Dispatch code walkStart := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
theorem walk_jump {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : WalkBatch.Table domain walkStart m :=
  WalkBatch.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_entry : WalkBatch.Entry code walkStart := by
  constructor
  · intro op v; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl

theorem walk_scan : WalkBatch.Linked text rodata dataAddress walkStart batchId :=
  ⟨⟨verifier_image, walk_entry, walk_dispatch, walk_batch_branch, batch_scan_headers, walk_pop⟩,
    walk_jump⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

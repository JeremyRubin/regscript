import VerifierBatch
import WalkScan
import WalkLoopScan
import WalkLoopRun
import BaseScan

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_dispatch : WalkBatch.Dispatch code walkStart := by
  constructor
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
theorem walk_jump {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : WalkBatch.Table domain walkStart m :=
  WalkBatch.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_entry : WalkBatch.Entry code walkStart := by
  constructor
  · intro op v; rfl
  · intro op w; rfl
  · intro w; rfl

theorem walk_scan : WalkBatch.Linked text rodata dataAddress walkStart batchId :=
  ⟨⟨verifier_image, walk_entry, walk_dispatch, walk_batch_branch, batch_scan_headers, walk_pop⟩,
    walk_jump⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_end : WalkBatch.EndCode code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_stack : WalkBatch.Locate code walkStart := by
  constructor
  intro op w
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_resume : WalkBatch.Resume code walkStart := by
  constructor
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_ranges : WalkBatch.Ranges text walkStart :=
  ⟨verifier_image, walk_entry, walk_end, walk_stack, walk_resume, walk_pop⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_count : WalkBatch.CountCode code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_revisit : WalkBatch.Revisit code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

theorem walk_continuations : WalkBatch.Continuations text walkStart :=
  ⟨walk_ranges, walk_count, walk_revisit⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_debit : WalkBatch.Debit code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_marker : WalkBatch.Marker code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl

theorem walk_flat : WalkBatch.Flat text walkStart :=
  ⟨verifier_image, walk_entry, walk_marker, walk_debit, walk_pop⟩

theorem walk_packed : WalkBatch.Packed text rodata dataAddress walkStart :=
  ⟨verifier_image, walk_entry, walk_debit, walk_dispatch, walk_pop, walk_jump⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_common : WalkBatch.Common code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

theorem walk_headers : WalkBatch.Headers text rodata dataAddress walkStart :=
  ⟨walk_packed, walk_marker, walk_common⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_loop_code : WalkBatch.LoopCode code walkStart batchId.reader := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_loop : WalkBatch.LoopEntry text walkStart batchId.reader :=
  ⟨byte_leaf, walk_loop_code, walk_pop⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_body_cost : WalkBatch.Fee code walkStart := by
  constructor
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_loop_push : WalkBatch.PushLoop code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_repeat : WalkBatch.LoopStep text walkStart batchId.reader :=
  ⟨walk_loop, walk_body_cost, walk_loop_push, walk_resume⟩

def baseSite : Base.Site := ⟨walkStart+742, batchId.reader, 3198⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_select : Base.Select code baseSite := by
  constructor
  · intro op v; rfl
  · constructor <;> intro op w <;> rfl
  · constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_pop : Link.Epilogue code (baseSite.start+78) 32 Base.slots := by
  intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_fixed : Base.Fixed code baseSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_widths {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : Base.Widths domain m :=
  Base.Widths.of_rodata rom (by decide +kernel) (by
    unfold Base.width
    rw [CSource.BaseScan.widths]
    decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_skip : Base.Skip code baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_equality : Base.Equality code baseSite := by
  constructor
  · constructor
    · intro op w; rfl
    · decide +kernel
    · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_hash : Base.VectorCode code baseSite 47 1 13 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_join : Base.VectorCode code baseSite 10 0 14 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_chain : Base.VectorCode code baseSite 27 4 15 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

theorem base_scan : Base.Scanner text rodata dataAddress baseSite :=
  ⟨base_select, base_fixed, base_skip, base_equality, base_hash, base_join, base_chain,
    byte_leaf, take_leaf, base_pop, base_widths⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

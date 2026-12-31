import BatchExecute
import BatchHeader
import BatchCursor
import VerifierLeaf
import RegScript.RV.Verifier.BatchId

/-! Instantiate the ID decision and return on the packed release link. -/
namespace RegScript.RV64.SailProof

open CSource Verifier

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem batch_pop : Batch.Pop code batchId := by
  intro op r
  rfl

/-- Start at the ID read in rs_batch_visit. Both rejection and a
continuation terminator return to the saved caller. An in-range ID
reaches the first descriptor load, before processing arguments. -/
theorem batch_dispatch {domain : Nat → Prop} {s : Cpu} {v caller : Registers} {m : RAM}
    {memory : Bytes} {r : Reader} {pc p count : Nat} {more : Bool}
    (entry : Ready s v (ptr batchId.start)) (ram : Covers s m domain)
    (h : Batch.Input domain v m memory r p count more)
    (frame : Batch.Frame domain v caller m pc) :
    ∃ a, Batch.Outcome text domain s batchId v caller pc count a
        (Batch.onWire more count (r.unread memory)) ∧
      readLE a 8 (v 8+16) = r.pos + min 1 (r.unread memory).length ∧
      (r.unread memory = [] → a = m) ∧
      (∀ b, (r.unread memory).head? = some b → readLE a 1 (v 2+31) = b.toNat) ∧
      ∀ i, (i < v 8+16 ∨ v 8+24 ≤ i) → i ≠ v 2+31 → a i = m i :=
  Batch.dispatchId (l := batchId) byte_leaf batch_layout batch_pop entry ram h frame

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_push : Batch.Push code batchId := by
  constructor
  · constructor <;> intro op r <;> rfl
  · intro op r; rfl

theorem batch_first : Batch.FromEntry text batchId :=
  Batch.firstId (l := batchId) byte_leaf batch_layout batch_push batch_pop

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_scan : Batch.Scan code batchId := by
  constructor <;> intro op r <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_debit : Batch.Debit code batchId := by
  constructor <;> intro op r <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_restore : Batch.Restore code batchId := by
  constructor <;> intro op r <;> rfl

theorem batch_execute : Batch.Execute code batchId :=
  ⟨batch_layout, batch_pop, batch_scan, batch_debit, batch_restore⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_words : Batch.Words code batchId 2348 := by
  constructor <;> constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_literal : Batch.Literal code batchId 2318 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_cursor : Batch.Cursor code batchId 2498 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_arguments : Batch.ArgumentCode text batchId 2348 2318 := by
  refine ⟨batch_layout, batch_pop, batch_words, uleb_leaf, batch_literal, take_leaf, ?_, ⟨_, batch_cursor⟩⟩
  intro op w
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_order : Batch.Order code batchId := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem batch_scan_code : Batch.ScanCode text batchId 2348 2318 :=
  ⟨byte_leaf, batch_scan, batch_arguments, batch_order⟩

theorem batch_scan_success : Batch.SuccessfulScan text batchId :=
  batch_first.batch batch_scan_code

theorem batch_scan_total : Batch.TotalScan text batchId :=
  batch_first.total batch_scan_code

theorem batch_scan_headers : Batch.HeaderScan text batchId :=
  batch_first.headers batch_scan_code batch_push.toGuard

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

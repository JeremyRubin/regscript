import ExecBankEditReadCode
import VerifierLeaf

/-! Bind the row checks and the call to read_cell. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem cellCall : Replay.callTarget code (3453+339) = some (address 4073) := by
  decide +kernel

open BankOp

private theorem editRowCheck : ∀ (front : Bool) op w, runSegment code op 4 (3453 + if front then 126 else 329) w =
    .tail (address (3453 + if front then 130 else 333)) (editRow op w) := by
  intro front op w; cases front <;> rfl

private theorem editFree : ∀ op w, runSegment code op 3 (3453+130) w =
    .read 4 (op.plus (w 9) 4) fun cap =>
    .read 4 (op.plus (w 9) 12) fun count =>
      let t := put (put w 11 (op.signed 32 cap)) 12 (op.signed 32 count)
      if t 12 = t 11 then .tail (address (3453+52)) t else .tail (address (3453+133)) t := by
  intro op w; rfl

private theorem editDirty : ∀ op w, runSegment code op 4 (3453+133) w =
    .read 2 (op.plus (w 8) 1874) fun flags =>
      let t := flagRegs op w 11 13 flags
      if t 11 = 0 then .tail (address (3453+261)) t else .tail (address (3453+137)) t := by
  intro op w; rfl

private theorem editLive : ∀ op w, runSegment code op 3 (3453+333) w =
    .read 8 (op.plus (w 2) 8) fun age =>
    .read 4 (op.plus (w 9) 12) fun count =>
      let t := put (put w 18 age) 11 count
      if t 18 ≥ t 11 then .tail (address (3453+52)) t else .tail (address (3453+336)) t := by
  intro op w; rfl

private theorem editInputCheck : ∀ op w, runSegment code op 3 (3453+336) w =
    .tail (address (3453+339)) (editInput op w) := by
  intro op w; rfl

private theorem editResult : ∀ op w, runSegment code op 1 (3453+341) w =
    if w 10 = 0 then .tail (address (3453+53)) w else .tail (address (3453+342)) w := by
  intro op w; rfl

private theorem editLoad : ∀ op w, runSegment code op 1 (3453+342) w =
    .read 8 (op.plus (w 2) 24) fun len =>
      .tail (address (3453+343)) (put w 14 len) := by
  intro op w; rfl

theorem bank_edit_read : BankOp.EditReadCode code 3453 4073 :=
  ⟨editRowCheck,editFree,editDirty,editLive,editInputCheck,cellCall,by decide,editResult,editLoad⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

import ExecBankCell
import ExecBankResident
import ExecBankAged
import ExecBankEditFee
import SourceRingRow

/-! Both writes check the destination row before fetching the source.
  BWRITE calls read_cell and PUSHFRONT inlines the clean register path. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8} {work : Work}

def rowReg (front : Bool) := if front then 9 else 18

def editRow (op : Alu) (front : Bool) (w : Registers) :=
  let t := put (put w 12 (op.left (w 11) 3)) 11 (op.left (w 11) 5)
  let t := put t 11 (op.minus (t 11) (t 12))
  put t (rowReg front) (op.plus (t 8) (t 11))

def editInput (op : Alu) (w : Registers) :=
  put (put (put w 12 (op.plus (w 2) 8)) 19 (op.plus (w 10) 0)) 11 (op.plus (w 13) 0)

structure EditReadCode (code : List Insn) (start entry : Nat) : Prop where
  row : ∀ (front : Bool) op w, runSegment code op 4 (start + if front then 146 else 37) w =
    .tail (address (start + if front then 150 else 41)) (editRow op front w)
  free : ∀ op w, runSegment code op 3 (start+150) w =
    .read 4 (op.plus (w 9) 4) fun cap =>
    .read 4 (op.plus (w 9) 12) fun count =>
      let t := put (put w 11 (op.signed 32 cap)) 12 (op.signed 32 count)
      if t 12 = t 11 then .tail (address (start+71)) t else .tail (address (start+153)) t
  dirty : ∀ op w, runSegment code op 4 (start+153) w =
    .read 2 (op.plus (w 8) 1874) fun flags =>
      let t := flagRegs op w 11 13 flags
      if t 11 = 0 then .tail (address (start+348)) t else .tail (address (start+157)) t
  live : ∀ op w, runSegment code op 2 (start+41) w =
    .read 4 (op.plus (w 18) 12) fun count =>
      let t := put w 11 count
      if w 9 ≥ t 11 then .tail (address (start+71)) t else .tail (address (start+43)) t
  input : ∀ op w, runSegment code op 3 (start+43) w =
    .tail (address (start+46)) (editInput op w)
  call : Replay.callTarget code (start+46) = some (address entry)
  room : address (start+48) < 2^64
  result : ∀ op w, runSegment code op 1 (start+48) w =
    if w 10 = 0 then .tail (address (start+72)) w else .tail (address (start+49)) w
  load : ∀ op w, runSegment code op 1 (start+49) w =
    .read 8 (op.plus (w 2) 16) fun len =>
      .tail (address (start+50)) (put w 14 len)

def feePC (start : Nat) (front : Bool) := start + if front then 373 else 50
def feeMachine (front : Bool) := if front then 10 else 19
def feeLength (front : Bool) := if front then 12 else 14

structure EditReady (domain : Nat → Prop) (v t : Registers) (pc : Nat) (a : RAM)
    (pool row : Nat) (front : Bool) (age len : Nat) : Prop extends Frame domain v t pc a where
  machine : t (feeMachine front) = v 10
  deques : t 8 = pool
  descriptor : t (rowReg front) = row
  size : t (feeLength front) = len
  offset : front = false → t 9 = age

structure EditSelection (domain : Nat → Prop) (v t : Registers) (pc : Nat) (m : RAM)
    (pool row : Nat) (front : Bool) : Prop extends Frame domain v t pc m where
  machine : t 10 = v 10
  dst : t 13 = v 13
  deques : t 8 = pool
  descriptor : t (rowReg front) = row

private theorem editRow.address (op : Alu) (front : Bool) (w : Registers) :
    editRow op front w (rowReg front) =
      op.plus (w 8) (op.minus (op.left (w 11) 5) (op.left (w 11) 3)) := by
  cases front <;> rfl

theorem EditReadCode.selectRow {entry : Nat}
    (code : EditReadCode (loadLinked text 0) start entry) (image : Link.Image text) (front : Bool)
    (hit : Link.AtPC text domain s fuel (start + if front then 146 else 37) w m)
    (frame : Frame domain v w pc m) (deques : w 8 = pool) (bank : w 11 = id)
    (machine : w 10 = v 10) (dst : w 13 = v 13) (small : id < 64) (room : pool+1876 ≤ 2^64) :
    ∃ t, EditSelection domain v t pc m pool (pool+24 * id) front ∧ (front = false → t 9 = w 9) ∧
      Link.AtPC text domain s (fuel+4) (start + if front then 150 else 41) t m := by
  have descriptor : editRow rv front w (rowReg front) = pool+24 * id := by
    rw [editRow.address, deques, bank]
    exact SourceOp.rowOffset small (by omega)
  refine ⟨_, ⟨?_, ?_, ?_, ?_, descriptor⟩, ?_,
    hit.then_tail image (by decide) (code.row front rv w)⟩
  · cases front <;> unfold editRow <;>
      (iterate 4 apply Frame.put _ _ _ (by decide)) <;> exact frame
  · cases front <;> exact machine
  · cases front <;> exact dst
  · cases front <;> exact deques
  · rintro rfl; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp

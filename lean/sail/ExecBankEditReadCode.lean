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

def editRow (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.left (w 9) 3)) 9 (op.left (w 9) 5)
  let t := put t 9 (op.minus (t 9) (t 11))
  put t 9 (op.plus (t 8) (t 9))

def editInput (op : Alu) (w : Registers) :=
  put (put (put w 12 (op.plus (w 2) 16)) 19 (op.plus (w 10) 0)) 11 (op.plus (w 13) 0)

structure EditReadCode (code : List Insn) (start entry : Nat) : Prop where
  row : ∀ (front : Bool) op w, runSegment code op 4 (start + if front then 126 else 329) w =
    .tail (address (start + if front then 130 else 333)) (editRow op w)
  free : ∀ op w, runSegment code op 3 (start+130) w =
    .read 4 (op.plus (w 9) 4) fun cap =>
    .read 4 (op.plus (w 9) 12) fun count =>
      let t := put (put w 11 (op.signed 32 cap)) 12 (op.signed 32 count)
      if t 12 = t 11 then .tail (address (start+52)) t else .tail (address (start+133)) t
  dirty : ∀ op w, runSegment code op 4 (start+133) w =
    .read 2 (op.plus (w 8) 1874) fun flags =>
      let t := flagRegs op w 11 13 flags
      if t 11 = 0 then .tail (address (start+261)) t else .tail (address (start+137)) t
  live : ∀ op w, runSegment code op 3 (start+333) w =
    .read 8 (op.plus (w 2) 8) fun age =>
    .read 4 (op.plus (w 9) 12) fun count =>
      let t := put (put w 18 age) 11 count
      if t 18 ≥ t 11 then .tail (address (start+52)) t else .tail (address (start+336)) t
  input : ∀ op w, runSegment code op 3 (start+336) w =
    .tail (address (start+339)) (editInput op w)
  call : Replay.callTarget code (start+339) = some (address entry)
  room : address (start+341) < 2^64
  result : ∀ op w, runSegment code op 1 (start+341) w =
    if w 10 = 0 then .tail (address (start+53)) w else .tail (address (start+342)) w
  load : ∀ op w, runSegment code op 1 (start+342) w =
    .read 8 (op.plus (w 2) 24) fun len =>
      .tail (address (start+343)) (put w 14 len)

def feePC (start : Nat) (front : Bool) := start + if front then 401 else 343
def feeMachine (front : Bool) := if front then 10 else 19
def feeLength (front : Bool) := if front then 12 else 14

structure EditReady (domain : Nat → Prop) (v t : Registers) (pc : Nat) (a : RAM)
    (pool row : Nat) (front : Bool) (age len : Nat) : Prop extends Frame domain v t pc a where
  machine : t (feeMachine front) = v 10
  deques : t 8 = pool
  descriptor : t 9 = row
  size : t (feeLength front) = len
  offset : front = false → t 18 = age

private theorem editRow.address (op : Alu) (w : Registers) :
    editRow op w 9 = op.plus (w 8) (op.minus (op.left (w 9) 5) (op.left (w 9) 3)) := rfl

private theorem editRow.frame (op : Alu) (frame : Frame domain v w pc m) :
    Frame domain v (editRow op w) pc m := by
  unfold editRow
  iterate 4 apply Frame.put _ _ _ (by decide)
  exact frame

theorem editRow.fields (frame : Frame domain v w pc m)
    (poolEq : w 8 = pool) (idEq : w 9 = id) (small : id < 64) (room : pool+1876 ≤ 2^64) :
    Frame domain v (editRow rv w) pc m ∧ editRow rv w 9 = pool+24 * id := by
  refine ⟨editRow.frame rv frame,?_⟩
  rw [editRow.address,poolEq,idEq]
  exact SourceOp.rowOffset small (by omega)

structure EditSelection (domain : Nat → Prop) (v t : Registers) (pc : Nat) (m : RAM)
    (pool row : Nat) : Prop extends Frame domain v t pc m where
  machine : t 10 = v 10
  dst : t 13 = v 13
  deques : t 8 = pool
  descriptor : t 9 = row

private theorem editRow.same (op : Alu) (w : Registers) :
    editRow op w 10 = w 10 ∧ editRow op w 13 = w 13 ∧ editRow op w 8 = w 8 :=
  ⟨rfl,rfl,rfl⟩

theorem EditReadCode.selectRow {entry : Nat}
    (code : EditReadCode (loadLinked text 0) start entry) (image : Link.Image text) (front : Bool)
    (hit : Link.AtPC text domain s fuel (start + if front then 126 else 329) w m)
    (frame : Frame domain v w pc m) (deques : w 8 = pool) (bank : w 9 = id)
    (machine : w 10 = v 10) (dst : w 13 = v 13) (small : id < 64) (room : pool+1876 ≤ 2^64) :
    ∃ t, EditSelection domain v t pc m pool (pool+24 * id) ∧
      Link.AtPC text domain s (fuel+4) (start + if front then 130 else 333) t m := by
  obtain ⟨here,descriptor⟩ := editRow.fields frame deques bank small room
  obtain ⟨mach,target,baseEq⟩ := editRow.same rv w
  exact ⟨_,⟨here,mach.trans machine,target.trans dst,baseEq.trans deques,descriptor⟩,
    hit.then_tail image (by decide) (code.row front rv w)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp

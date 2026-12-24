import BatchInvokeRun
import WalkHeaderDebitCode

/-! Linked execution path shared by literal and bank arguments.
  Compare the rounded byte cost before adding one to avoid relying
  on a widened or wrapping balance subtraction. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}

def pricedArg (op : Alu) (w : Registers) (len remaining : Nat) :=
  let t := put (put (put w 13 len) 10 remaining) 11 (op.plus len 7)
  put t 11 (WalkBatch.units op len)

def paidArg (op : Alu) (w : Registers) (spent p : Nat) :=
  let t := put (put (put w 14 (op.signed 32 spent)) 11 (op.plus (w 11) 1)) 12 p
  put (put t 10 (op.subWord (w 10) (t 11))) 11 (op.plus (t 14) (t 11))

def writeArgs (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 9) 0)) 11 (op.plus (w 22) 0)

structure Payment (code : List Insn) (l : Site) (writePC : Nat) : Prop where
  price : ∀ op w, runSegment code op 5 (l.start+79) w =
    .read 8 (op.plus (w 2) 56) fun len =>
    .read 4 (op.plus (w 9) 20) fun remaining =>
      let t := pricedArg op w len remaining
      if t 11 ≥ t 10 then .tail (address l.reject) t else .tail (address (l.start+84)) t
  pay : ∀ op w, runSegment code op 7 (l.start+84) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
    .read 8 (op.plus (w 2) 48) fun p =>
      let t := paidArg op w spent p
      .write 4 (op.plus (w 9) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 10)) (.tail (address (l.start+91)) t)
  setup : ∀ op w, runSegment code op 4 (l.start+91) w =
    runSegment code op 2 (l.start+93) (writeArgs op w)
  target : Replay.callTarget code (l.start+93) = some (address writePC)
  status : ∀ w, runSegment code rv 1 (l.start+95) w =
    if w 10 ≠ 0 then .tail (address (l.start+39)) w else .tail (address (l.start+96)) w
  failure : ∀ w, runSegment code rv 1 (l.start+96) w = .tail (address l.reject) w

theorem argUnits (small : n ≤ 520) : WalkBatch.units rv n = VM.units n := by
  change ((n+7) % 2^64) >>> 3 = _
  rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rfl

theorem argCost (small : n ≤ 520) (abi : SizeABI) :
    debit (1 + spanUnits abi n 8) work =
      if VM.units n ≥ work.remaining.toNat then some (false, work)
      else some (true, WalkBatch.bodyCost work (VM.units n + 1)) := by
  rw [spanUnits_eq abi n small, Nat.add_comm 1, debit_eq]
  split <;> split <;> first | rfl | omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch

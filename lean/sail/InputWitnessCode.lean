import InputItem
import Link.Spills

/-! The linked verifier saves the caller only after checking the first
  two items. Its second size prefix uses the transmitted program length. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base start pc fuel wire bytes len ptr n : Nat}

def pushed (op : Alu) (w : Registers) := put w 2 (op.plus (w 2) (2^64-464))

def counted (op : Alu) (w : Registers) :=
  let t := put (put w 17 (op.plus (w 5) (w 17))) 7 0x3d1000
  put (put t 29 (op.plus (t 17) (w 29))) 14 (op.plus (t 7) (2^64-1792))

structure CountCode (code : List Insn) (start : Nat) : Prop where
  save : ∀ op w, runSegment code op 3 (start+60) w =
    let t := pushed op w
    Spill.save op w (t 2) (.tail (address (start+63)) t) slots
  high : ∀ op w, runSegment code op 2 (start+47) w =
    let t := put w 14 (op.right (w 5) 16)
    if t 14 = 0 then .tail (address (start+51)) t else .tail (address (start+49)) t
  five : ∀ op w, runSegment code op 2 (start+49) w =
    .tail (address (start+52)) (put w 29 (op.plus 0 5))
  three : ∀ op w, runSegment code op 1 (start+51) w =
    .tail (address (start+52)) (put w 29 (op.plus 0 3))
  tiny : ∀ op w, runSegment code op 2 (start+52) w =
    let t := put w 14 (op.plus 0 253)
    if w 5 ≥ t 14 then .tail (address (start+55)) t else .tail (address (start+54)) t
  one : ∀ op w, runSegment code op 1 (start+54) w =
    .tail (address (start+55)) (put w 29 (op.plus 0 1))
  total : ∀ op w, runSegment code op 5 (start+55) w =
    let t := counted op w
    if t 14 < t 29 then .tail (address (start+100)) t else .tail (address (start+60)) t

def spans (op : Alu) (w : Registers) (wire bytes ptr n : Nat) :=
  put (put (put (put (put w 17 wire) 6 bytes) 5 ptr) 14 n) 7 (op.plus 0 4)

structure SelectCode (code : List Insn) (start : Nat) : Prop where
  load : ∀ op w, runSegment code op 8 (start+85) w =
    .read 8 (op.plus (w 12) 16) fun wire =>
    .read 8 (op.plus (w 12) 24) fun bytes =>
    .read 8 (op.plus (w 12) 32) fun ptr =>
    .read 8 (op.plus (w 12) 40) fun n =>
    let t := spans op w wire bytes ptr n
    .write 8 (op.plus (w 2) 432) wire <|
    .write 8 (op.plus (w 2) 440) bytes <|
    if w 13 ≠ t 7 then .tail (address (start+103)) t else .tail (address (start+93)) t
  absent : ∀ op w, runSegment code op 2 (start+103) w =
    .tail (address (start+105)) (put (put w 7 (op.plus 0 0)) 6 (op.plus 0 0))
  length : ∀ op w, runSegment code op 2 (start+93) w =
    .read 8 (op.plus (w 12) 56) fun len =>
    let t := put w 6 len
    if len = 0 then .tail (address (start+193)) t else .tail (address (start+95)) t
  tag : ∀ op w, runSegment code op 4 (start+95) w =
    .read 8 (op.plus (w 12) 48) fun p =>
    .read 1 (op.plus p 0) fun b =>
    let t := put (put (put w 7 p) 13 b) 17 (op.plus 0 80)
    if t 13 = t 17 then .tail (address (start+105)) t else .tail (address (start+99)) t
  reject : ∀ op w, runSegment code op 1 (start+99) w =
    .tail (address (start+193)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

import BatchCursor
import ExecBankCursorFrame
import Link.Memory

/-! Linked rs_cursor instructions after the shared binding check.
  Relative arguments copy the old age before decoding a signed delta. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def positionRegs (op : Alu) (w : Registers) (ages : Nat) :=
  let slot := op.left (w 16) 2
  let t := put (put w 8 ages) 16 slot
  put (put t 11 (op.mask (w 11) 1)) 8 (op.plus ages slot)

def readArgs (op : Alu) (w : Registers) :=
  let t := put (put (put w 19 (op.plus (w 13) 0)) 9 (op.plus (w 10) 0)) 18 (op.plus (w 14) 0)
  let t := put (put t 10 (op.plus (w 2) 12)) 20 (op.plus (w 12) 0)
  put (put t 12 (op.plus 0 4)) 11 (op.plus (w 8) 0)

def relative (op : Alu) (w : Registers) (prev : Nat) :=
  let high := op.left (w 20) 63
  let mask := srai high 63
  let delta := op.xor (op.shift (w 20) 1) mask
  let t := put (put (put w 10 (op.shift (w 20) 1)) 11 prev) 20 high
  put (put (put t 12 mask) 10 delta) 11 (op.plus delta prev)

def bankRegs (op : Alu) (w : Registers) :=
  let high := op.left (w 15) 32
  let small := op.right high 29
  let offset := op.minus (op.right high 27) small
  let t := put (put (put (put w 15 high) 12 small) 15 (op.right high 27)) 15 offset
  put t 10 (op.plus (w 10) offset)

def writeArgs (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.plus (w 2) 8)) 12 (op.plus 0 4)
  put (put t 10 (op.plus (w 8) 0)) 8 (op.plus (w 14) 0)

structure Code (code : List Insn) (start : Nat) : Prop where
  check : ∃ l, Batch.Cursor code l start
  layout : Layout code start
  position : ∀ op w, runSegment code op 5 (start+19) w =
    .read 8 (op.plus (w 10) 1568) fun ages =>
      let t := positionRegs op w ages
      if t 11 ≠ 0 then .tail (address (start+29)) t else .tail (address (start+24)) t
  absolute : ∀ op w, runSegment code op 3 (start+24) w =
    let t := put w 11 (op.left (w 12) 32)
    .tail (address (start+48)) (put t 11 (op.right (t 11) 32))
  read : ∀ op w, runSegment code op 7 (start+29) w =
    .tail (address (start+36)) (readArgs op w)
  get : Replay.callTarget code (start+36) = some (address 49152)
  delta : ∀ op w, runSegment code op 7 (start+38) w =
    .read 4 (op.plus (w 2) 12) fun prev =>
      let t := relative op w prev
      if op.signedKey (t 11) < op.signedKey 0 then .tail (address (start+66)) t
      else .tail (address (start+45)) t
  bank : ∀ op w, runSegment code op 3 (start+45) w =
    .read 4 (op.plus (w 19) 0) fun id =>
      let t := put (put w 15 (op.signed 32 id)) 14 (op.plus (w 18) 0)
      .tail (address (start+48)) (put t 10 (op.plus (w 9) 0))
  limit : ∀ op w, runSegment code op 7 (start+48) w =
    let t := bankRegs op w
    .read 4 (op.plus (t 10) 12) fun count =>
      let u := put t 10 count
      if u 11 ≥ u 10 then .tail (address (start+66)) u else .tail (address (start+55)) u
  write : ∀ op w, runSegment code op 5 (start+55) w =
    .write 4 (op.plus (w 2) 8) (op.low (w 11))
      (.tail (address (start+60)) (writeArgs op w))
  set : Replay.callTarget code (start+60) = some (address 49152)
  done : ∀ op w, runSegment code op 4 (start+62) w =
    .read 4 (op.plus (w 2) 8) fun value =>
      .write 8 (op.plus (w 8) 0) value
        (.tail (address (start+67)) (put (put w 10 (op.plus 0 1)) 11 value))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor

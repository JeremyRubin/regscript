import BatchCursor
import ExecBankCursorFrame
import Link.Memory

/-! The batch cursor updates one word and publishes the selected age. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def relative (op : Alu) (w : Registers) (prev : Nat) :=
  let high := op.left (w 12) 63
  let mask := srai high 63
  let half := op.shift (w 12) 1
  let delta := op.xor half mask
  let t := put (put (put w 11 prev) 13 half) 12 high
  put (put (put t 12 mask) 12 delta) 11 (op.plus delta prev)

def bankRegs (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.left (w 17) 3)) 17 (op.left (w 17) 5)
  let t := put t 12 (op.minus (t 17) (t 12))
  put t 12 (op.plus (w 15) (t 12))

structure Code (code : List Insn) (start : Nat) : Prop where
  check : ∃ l, Batch.Cursor code l start
  parity : ∀ op w, runSegment code op 2 (start+12) w =
    let t := put w 11 (op.mask (w 11) 1)
    if t 11 ≠ 0 then .tail (address (start+17)) t else .tail (address (start+14)) t
  absolute : ∀ op w, runSegment code op 3 (start+14) w =
    let t := put w 11 (op.left (w 12) 32)
    .tail (address (start+27)) (put t 11 (op.right (t 11) 32))
  delta : ∀ op w, runSegment code op 10 (start+17) w =
    .read 8 (op.plus (w 15) 1568) fun ages =>
      let t := put (put w 11 ages) 13 (op.left (w 16) 2)
      let t := put t 11 (op.plus ages (t 13))
      .read 4 (op.plus (t 11) 0) fun prev =>
        let u := relative op t prev
        if op.signedKey (u 11) < op.signedKey 0 then .tail (address (start+39)) u
        else .tail (address (start+27)) u
  limit : ∀ op w, runSegment code op 6 (start+27) w =
    let t := bankRegs op w
    .read 4 (op.plus (t 12) 12) fun count =>
      let u := put t 12 count
      if u 11 ≥ u 12 then .tail (address (start+39)) u else .tail (address (start+33)) u
  write : ∀ op w, runSegment code op 6 (start+33) w =
    .read 8 (op.plus (w 15) 1568) fun ages =>
      let t := put (put w 12 ages) 16 (op.left (w 16) 2)
      let u := put t 12 (op.plus ages (t 16))
      .write 4 (op.plus (u 12) 0) (op.low (w 11)) <|
      .write 8 (op.plus (w 14) 0) (w 11) <|
      dispatch code.length (jalrTarget (w 1) 0) u (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor

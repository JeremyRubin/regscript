import InputReserveFrameCode

/-! The accumulator starts empty with one participating input. The
  emitted mask and word operations settle a single contribution. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

def accumulated (op : Alu) (w : Registers) :=
  let flag := op.ltU (w 20) (w 26)
  let left := op.plus (w 18) (2^64-1)
  let mask := op.subWord 0 flag
  let cost := op.mask mask (w 11)
  let sum := op.addWord cost (w 20)
  let t := put (put (put (put w 12 flag) 18 left) 12 mask) 11 cost
  put (put t 20 sum) 21 (op.plus (w 21) 16)

def settled (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 12 (op.signed 32 n)) 10 (op.left (w 10) 63)
  put (put t 10 (srai (t 10) 63)) 10 (op.mask (srai (t 10) 63) (w 20))

structure ChargeCode (c : List Insn) : Prop where
  defaultCost : ∀ op w, runSegment c op 1 (48+88) w =
    .tail (address (48+89)) (put w 11 (op.plus (w 19) 164))
  flag : ∀ op w, runSegment c op 2 (48+89) w =
    .tail (address (48+54)) (put w 10 (op.plus 0 1))
  add : ∀ op w, runSegment c op 7 (48+54) w =
    let t := accumulated op w
    if t 18 = 0 then .tail (address (48+125)) t else .tail (address (48+61)) t
  settle : ∀ op w, runSegment c op 5 (48+125) w =
    .read 4 (op.plus (w 9) 0) fun n =>
    let t := settled op w n
    if t 12 < t 10 then .tail (address (48+26)) t else .tail (address (48+130)) t
  pay : ∀ op w, runSegment c op 1 (48+130) w = .tail (address (48+119)) w
  publish : ∀ op w, runSegment c op 6 (48+119) w =
    let t := put (put w 12 (op.subWord (w 12) (w 10))) 10 (op.left (w 10) 2)
    .write 4 (op.plus (w 9) 0) (op.low (t 12)) <|
    .write 4 (op.plus (w 8) 0) (op.low (t 10)) <|
    .tail (address (48+27)) (put t 10 (op.plus 0 1))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem charge_code : ChargeCode code := by
  constructor <;> intro op w <;> rfl

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

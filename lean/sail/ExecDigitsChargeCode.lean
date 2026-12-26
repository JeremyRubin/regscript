import ExecBaseByteCode
import ExecPolicyVerifyCharge
import WalkCharges
import RegScript.ReleaseDigitFields

/-! DIGITS splits its count across two operand bytes. The linked
  code keeps count and width in registers while checking the source
  and charging one work unit per output digit before the loop. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace DigitsCharge

open ReleaseDigitFields CSource.Charge
open WalkBatch (receipt bodyCost receipt_outside)

def packed (op : Alu) (w : Registers) (hi lo off len : Nat) :=
  let top := op.left hi 63
  let low := op.right lo 3
  let bottom := op.mask lo 7
  let high := op.right top 58
  let count := op.join low high
  let t := put (put (put (put w 11 hi) 12 lo) 10 off) 14 len
  let t := put (put (put t 11 top) 13 low) 12 bottom
  let t := put (put t 15 high) 11 (op.plus bottom 1)
  put (put t 13 count) 13 (op.plus count 1)

def span (op : Alu) (w : Registers) :=
  let bits := op.mul (w 13) (w 11)
  let t := put (put w 12 bits) 12 (op.plus bits (w 10))
  put t 14 (op.left (w 14) 3)

def debit (op : Alu) (w : Registers) (spent ptr : Nat) :=
  let neg := op.plus 0 (2^64-1)
  let shift := op.leftWord neg (w 11)
  let dst := op.plus (w 2) 536
  let t := put (put w 17 (op.subWord (w 12) (w 13))) 5 (op.signed 32 spent)
  let t := put (put (put t 12 ptr) 15 neg) 14 dst
  let t := put (put (put t 16 shift) 15 (op.plus dst (w 13))) 16 (op.xor shift (2^64-1))
  put t 5 (op.plus (op.signed 32 spent) (w 13))

def loopRegs (op : Alu) (w : Registers) :=
  put (put w 17 (op.plus 0 8)) 5 (op.plus (w 10) 0)

end DigitsCharge

open DigitsCharge in
structure DigitsCharge (code : List Insn) (start : Nat) : Prop where
  fields : ∀ op w, runSegment code op 11 (start+236) w =
    .read 1 (op.plus (w 2) 1583) fun hi =>
    .read 1 (op.plus (w 2) 1567) fun lo =>
    .read 1 (op.plus (w 2) 1568) fun off =>
    .read 8 (op.plus (w 2) 24) fun len =>
      .tail (address (start+247)) (packed op w hi lo off len)
  range : ∀ op w, runSegment code op 4 (start+247) w =
    let t := span op w
    if t 14 < t 12 then .tail (address (start+334)) t else .tail (address (start+251)) t
  budget : ∀ op w, runSegment code op 2 (start+251) w =
    .read 4 (op.plus (w 8) 20) fun remaining =>
      let t := put w 12 (op.signed 32 remaining)
      if t 12 < t 13 then .tail (address (start+334)) t else .tail (address (start+253)) t
  pay : ∀ op w, runSegment code op 14 (start+253) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := debit op w spent ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 5)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 17)) <|
        .tail (address (start+320)) (loopRegs op t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp

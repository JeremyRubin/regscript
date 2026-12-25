import ExecBaseByteCode
import ExecPolicyVerifyCharge
import WalkLoopCharge
import RegScript.ReleaseDigitFields

/-! Packed DIGITS splits its count across two operand bytes. The
  linked code stores count and width in scratch, checks the source
  and charges one work unit per output digit before the loop. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace DigitsCharge

open ReleaseDigitFields CSource.Charge
open WalkBatch (receipt bodyCost receipt_outside)

def packed (op : Alu) (w : Registers) (hi lo : Nat) :=
  let top := op.left hi 63
  let low := op.right lo 3
  let bottom := op.mask lo 7
  let high := op.right top 58
  let count := op.join low high
  let t := put (put w 10 hi) 11 lo
  let t := put (put (put t 10 top) 12 low) 11 bottom
  let t := put (put t 10 high) 11 (op.plus bottom 1)
  put (put t 10 count) 13 (op.plus count 1)

def span (op : Alu) (w : Registers) (off len : Nat) :=
  let bits := op.mul (w 11) (w 13)
  let t := put (put (put w 10 off) 12 len) 14 bits
  put (put t 14 (op.plus bits off)) 12 (op.left len 3)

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
  fields : ∀ op w, runSegment code op 12 (start+242) w =
    .read 1 (op.plus (w 2) 536) fun hi =>
    .read 1 (op.plus (w 2) 1566) fun lo =>
      let t := packed op w hi lo
      .write 1 (op.plus (w 2) 1567) (op.byte (t 13)) <|
      .write 1 (op.plus (w 2) 1583) (op.byte (t 11)) <|
        .tail (address (start+375)) t
  range : ∀ op w, runSegment code op 6 (start+375) w =
    .read 1 (op.plus (w 2) 1568) fun off =>
    .read 8 (op.plus (w 2) 24) fun len =>
      let t := span op w off len
      if t 12 < t 14 then .tail (address (start+825)) t else .tail (address (start+381)) t
  budget : ∀ op w, runSegment code op 2 (start+381) w =
    .read 4 (op.plus (w 8) 20) fun remaining =>
      let t := put w 12 (op.signed 32 remaining)
      if t 12 < t 13 then .tail (address (start+825)) t else .tail (address (start+383)) t
  pay : ∀ op w, runSegment code op 14 (start+383) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := debit op w spent ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 5)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 17)) <|
        .tail (address (start+409)) (loopRegs op t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp

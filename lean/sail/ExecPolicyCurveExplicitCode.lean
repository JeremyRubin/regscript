import ExecPolicyCurveReadCode
import ExecPolicyVerifyCharge
import VerifierTake

/-! The explicit descriptor consists of the width byte and six fields.
  Charge for both parts before querying the verifier's domain slot. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

def takeArgs (op : Alu) (w : Registers) :=
  let size := op.minus (op.left (w 10) 3) (op.left (w 10) 1)
  let t := put (put w 11 (op.left (w 10) 1)) 10 (op.left (w 10) 3)
  put (put (put t 11 size) 12 (op.plus (w 2) 16)) 10 (op.plus (w 19) 0)

def costRegs (op : Alu) (w : Registers) (width size balance : Nat) :=
  let limbs := op.right (op.plus width 7) 3
  let quad := op.left (op.mul limbs limbs) 2
  let price := op.plus quad (op.right (op.plus size 8) 3)
  let t := put (put w 10 width) 18 size
  let t := put (put t 10 (op.plus width 7)) 11 (op.plus size 8)
  let t := put (put t 12 limbs) 11 (op.right (op.plus size 8) 3)
  let t := put (put t 10 balance) 12 (op.mul limbs limbs)
  put (put t 12 quad) 11 price

def chargeRegs (op : Alu) (w : Registers) (spent table data : Nat) :=
  let t := put w 13 (op.signed 32 spent)
  let t := put (put (put t 12 table) 10 (op.subWord (w 10) (w 11))) 13
    (op.plus (op.signed 32 spent) (w 11))
  put t 11 data

def domainRegs (op : Alu) (w : Registers) (user policy : Nat) :=
  let t := put (put (put w 10 user) 9 (op.plus (w 11) (w 9))) 18 (op.plus (w 18) 1)
  put (put (put t 11 (op.plus (t 9) 0)) 12 (op.plus (t 18) 0)) 1 (address (policy+409))

structure ExplicitCode (code : List Insn) (policy take : Nat) : Prop where
  setup : ∀ op w, runSegment code op 7 (policy+372) w =
    runSegment code op 2 (policy+377) (takeArgs op w)
  call : Replay.callTarget code (policy+377) = some (address take)
  status : ∀ w, runSegment code rv 1 (policy+379) w =
    if w 10 = 0 then .tail (address (policy+855)) w else .tail (address (policy+380)) w
  leading : ∀ op w, runSegment code op 3 (policy+380) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 1 (op.plus ptr 0) fun b =>
      let t := put (put w 10 ptr) 10 b
      if b = 0 then .tail (address (policy+855)) t else .tail (address (policy+383)) t
  price : ∀ op w, runSegment code op 11 (policy+383) w =
    .read 1 (op.plus (w 2) 560) fun width =>
    .read 8 (op.plus (w 2) 24) fun size =>
    .read 4 (op.plus (w 8) 20) fun balance =>
      let t := costRegs op w width size balance
      if balance < t 11 then .tail (address (policy+854)) t else .tail (address (policy+394)) t
  charge : ∀ op w, runSegment code op 7 (policy+394) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 8) 8) fun table =>
    .read 8 (op.plus (w 19) 0) fun data =>
      let t := chargeRegs op w spent table data
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
      .tail (address (policy+401)) t
  query : ∀ op w, runSegment code op 2 (policy+401) w =
    .read 8 (op.plus (w 12) 56) fun callback =>
      let t := put w 13 callback
      if callback = 0 then .tail (address (policy+854)) t else .tail (address (policy+403)) t
  request : ∀ op w, runSegment code op 6 (policy+403) w =
    .read 8 (op.plus (w 12) 0) fun user =>
      dispatch code.length (jalrTarget (w 13) 0) (domainRegs op w user policy)
        (runSegment code op 0)
  answer : ∀ w, runSegment code rv 1 (policy+409) w =
    if w 10 = 0 then .tail (address (policy+855)) w else .tail (address (policy+410)) w
  install : ∀ op w, runSegment code op 8 (policy+410) w =
    .read 1 (op.plus (w 2) 560) fun width =>
      let id := op.plus 0 (2^64-1)
      .write 4 (op.plus (w 8) 320) (op.low id) <|
      .write 4 (op.plus (w 8) 324) (op.low width) <|
      .write 8 (op.plus (w 8) 328) (w 9) <|
      .write 8 (op.plus (w 8) 336) (w 18) <|
      .tail (address (policy+855)) (put (put (put w 10 width) 11 id) 10 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve

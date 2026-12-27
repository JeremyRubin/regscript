import ExecPolicyArithResultStores
import VerifierCompact
import RegScript.RV.Transfer

/-! LOADCOMPACT decodes into a local eight-byte slot. The upper
  half of that word determines whether the fee is one or two units.
  The funded arm emits the same byte stores as ADD and SUB. -/
namespace RegScript.RV64.SailProof.PolicyOp.LoadCompact

noncomputable section

open Verifier

def fee (n : Nat) := 1 + (if n < 2^32 then 0 else 1)

def priced (op : Alu) (w : Registers) (n left : Nat) :=
  let high := op.right n 32
  let t := put (put (put w 10 n) 13 left) 11 high
  put (put t 12 (op.ltU 0 high)) 12 (op.plus (op.ltU 0 high) 1)

def paid (op : Alu) (w : Registers) (spent : Nat) :=
  let n := w 10
  let t := put (put w 13 (op.subWord (w 13) (w 12))) 14 (op.signed 32 spent)
  let t := put (put (put t 15 (op.right n 8)) 16 (op.right n 16)) 17 (op.right n 24)
  let t := put (put t 12 (op.plus (t 14) (w 12))) 14 (op.right n 40)
  let t := put (put t 12 (op.right n 48)) 10 (op.right n 56)
  put t 12 (op.plus (w 2) 16)

structure Code (text : List Nat) (policy compact : Nat) : Prop where
  leaf : Link.Leaf text compact rsCompactBytes
  args : ∀ op w, runSegment (loadLinked text 0) op 2 (policy+205) w =
    .tail (address (policy+207))
      (put (put w 10 (op.plus (w 8) 40)) 11 (op.plus (w 2) 544))
  target : Replay.callTarget (loadLinked text 0) (policy+207) = some (address compact)
  valid : ∀ w, runSegment (loadLinked text 0) rv 1 (policy+209) w =
    if w 10 = 0 then .tail (address (policy+855)) w else .tail (address (policy+210)) w
  cost : ∀ op w, runSegment (loadLinked text 0) op 6 (policy+210) w =
    .read 8 (op.plus (w 2) 544) fun n =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := priced op w n left
      if left < t 12 then .tail (address (policy+854)) t else .tail (address (policy+216)) t
  debit : ∀ op w n left,
    runSegment (loadLinked text 0) op 21 (policy+216) (priced op w n left) =
      let t := priced op w n left
      .read 4 (op.plus (w 8) 16) fun spent =>
      .write 4 (op.plus (w 8) 16) (op.low (op.plus (op.signed 32 spent) (t 12))) <|
      .write 4 (op.plus (w 8) 20) (op.low (op.subWord left (t 12))) <|
      Arith.emit op (w 2) n (.tail (address (policy+695)) (paid op t spent))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.LoadCompact

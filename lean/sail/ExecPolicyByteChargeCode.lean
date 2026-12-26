import ExecPolicyByteState

/-! Packed byte operations charge for both input lengths together.
  Only the output buffer uses the larger of the two lengths. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

open WalkBatch

def priced (op : Alu) (w : Registers) (x left : Nat) :=
  let t := put (put w 11 x) 12 left
  let n := op.plus (w 10) x
  put (put (put t 13 n) 13 (op.plus n 7)) 13 (units op n)

def paid (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 14 (op.signed 32 spent)) 12 (op.subWord (w 12) (w 13))
  put t 13 (op.plus (t 14) (w 13))

structure ChargeCode (code : List Insn) (policy : Nat) : Prop where
  cost : ∀ op w, runSegment code op 6 (policy+277) w =
    .read 8 (op.plus (w 2) 568) fun x =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := priced op w x left
      if left < t 13 then .tail (address (policy+854)) t else .tail (address (policy+283)) t
  debit : ∀ op w, runSegment code op 5 (policy+283) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := paid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 12)) <|
        .tail (address (policy+288)) t
  sizes : ∀ op w, runSegment code op 2 (policy+288) w =
    let t := put w 13 (op.plus (w 11) 0)
    if w 10 < w 11 then .tail (address (policy+291)) t else .tail (address (policy+290)) t
  right : ∀ op w, runSegment code op 1 (policy+290) w =
    .tail (address (policy+291)) (put w 13 (op.plus (w 10) 0))
  reverse : ∀ op w, runSegment code op 2 (policy+291) w =
    let t := put w 12 (op.plus 0 41)
    if w 18 = t 12 then .tail (address (policy+576)) t else .tail (address (policy+293)) t
  invert : ∀ op w, runSegment code op 2 (policy+293) w =
    let t := put w 12 (op.plus 0 40)
    if w 18 ≠ t 12 then .tail (address (policy+588)) t else .tail (address (policy+295)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp

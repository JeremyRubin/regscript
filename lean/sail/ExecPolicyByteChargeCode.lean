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
  cost : ∀ op w, runSegment code op 6 (policy+271) w =
    .read 8 (op.plus (w 2) 584) fun x =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := priced op w x left
      if left < t 13 then .tail (address (policy+848)) t else .tail (address (policy+277)) t
  debit : ∀ op w, runSegment code op 5 (policy+277) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := paid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 12)) <|
        .tail (address (policy+282)) t
  sizes : ∀ op w, runSegment code op 2 (policy+282) w =
    let t := put w 13 (op.plus (w 11) 0)
    if w 10 < w 11 then .tail (address (policy+285)) t else .tail (address (policy+284)) t
  right : ∀ op w, runSegment code op 1 (policy+284) w =
    .tail (address (policy+285)) (put w 13 (op.plus (w 10) 0))
  reverse : ∀ op w, runSegment code op 2 (policy+285) w =
    let t := put w 12 (op.plus 0 41)
    if w 18 = t 12 then .tail (address (policy+570)) t else .tail (address (policy+287)) t
  invert : ∀ op w, runSegment code op 2 (policy+287) w =
    let t := put w 12 (op.plus 0 40)
    if w 18 ≠ t 12 then .tail (address (policy+582)) t else .tail (address (policy+289)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp

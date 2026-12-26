import ExecPolicyPairRun

/-! EQUAL selects the longer of the two decoded spans and charges
  its rounded length. The length comparison occurs after both stores. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

open WalkBatch

def equalSizes (w : Registers) (x y n : Nat) :=
  put (put (put w 12 x) 10 y) 13 n

def equalPriced (op : Alu) (w : Registers) (left : Nat) :=
  put (put (put w 11 left) 13 (op.plus (w 13) 7)) 13 (units op (w 13))

def equalPaid (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 14 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 13))
  put t 13 (op.plus (t 14) (w 13))

structure EqualCode (code : List Insn) (policy : Nat) : Prop where
  sizes : ∀ op w, runSegment code op 4 (policy+340) w =
    .read 8 (op.plus (w 2) 24) fun x =>
    .read 8 (op.plus (w 2) 568) fun y =>
      let t := equalSizes w x y (op.plus x 0)
      if y < x then .tail (address (policy+345)) t else .tail (address (policy+344)) t
  right : ∀ op w, runSegment code op 1 (policy+344) w =
    .tail (address (policy+345)) (put w 13 (op.plus (w 10) 0))
  cost : ∀ op w, runSegment code op 4 (policy+345) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := equalPriced op w left
      if left < t 13 then .tail (address (policy+854)) t else .tail (address (policy+349)) t
  debit : ∀ op w, runSegment code op 6 (policy+349) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := equalPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        if w 12 ≠ w 10 then .tail (address (policy+907)) t else .tail (address (policy+355)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair

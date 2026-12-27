import ExecPolicyPairRun

/-! BOOLAND and BOOLOR charge the two lengths together. Only after
  the balance check does the handler load the first pointer and
  choose a short-circuit traversal. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

open WalkBatch

def boolPriced (op : Alu) (w : Registers) (x y left : Nat) :=
  let t := put (put (put w 11 x) 10 y) 12 left
  let n := op.plus x y
  put (put (put t 13 n) 13 (op.plus n 7)) 13 (units op n)

def boolPaid (op : Alu) (w : Registers) (spent ptr : Nat) :=
  let t := put (put w 14 (op.signed 32 spent)) 15 (op.subWord (w 12) (w 13))
  let t := put t 12 ptr
  put (put t 13 (op.plus (t 14) (w 13))) 14 (op.plus 0 8)

structure BoolCode (code : List Insn) (policy : Nat) : Prop where
  cost : ∀ op w, runSegment code op 7 (policy+118) w =
    .read 8 (op.plus (w 2) 24) fun x =>
    .read 8 (op.plus (w 2) 568) fun y =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := boolPriced op w x y left
      if left < t 13 then .tail (address (policy+854)) t else .tail (address (policy+125)) t
  debit : ∀ op w, runSegment code op 8 (policy+125) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := boolPaid op w spent ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 15)) <|
        if w 18 ≠ t 14 then .tail (address (policy+732)) t else .tail (address (policy+133)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair

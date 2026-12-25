import ExecPolicyPairRun

/-! BOOLAND and BOOLOR charge the two lengths together. Only after
  the balance check does the handler load the first pointer and
  choose a short-circuit traversal. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

open WalkBatch

def boolPriced (op : Alu) (w : Registers) (x y left : Nat) :=
  let t := put (put (put w 13 x) 10 y) 11 left
  let n := op.plus x y
  put (put (put t 12 n) 12 (op.plus n 7)) 12 (units op n)

def boolPaid (op : Alu) (w : Registers) (spent pool ptr : Nat) :=
  let t := put (put w 15 (op.signed 32 spent)) 16 (op.subWord (w 11) (w 12))
  let t := put (put t 11 pool) 14 ptr
  put (put t 12 (op.plus (t 15) (w 12))) 15 (op.plus 0 8)

structure BoolCode (code : List Insn) (policy : Nat) : Prop where
  cost : ∀ op w, runSegment code op 7 (policy+187) w =
    .read 8 (op.plus (w 2) 24) fun x =>
    .read 8 (op.plus (w 2) 568) fun y =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := boolPriced op w x y left
      if left < t 12 then .tail (address (policy+987)) t else .tail (address (policy+194)) t
  debit : ∀ op w, runSegment code op 9 (policy+194) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 8) 352) fun pool =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := boolPaid op w spent pool ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 16)) <|
        if w 18 ≠ t 15 then .tail (address (policy+875)) t else .tail (address (policy+203)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair

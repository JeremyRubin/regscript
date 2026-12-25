import ExecVerifyEqualActive
import ExecPolicyPairEqualCode
import Link.Memory

/-! VERIFY_EQUAL uses the same length selection and meter arithmetic as
  EQUAL. Its comparison returns directly through the base epilogue. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

open PolicyOp.Pair

structure EqualCompare (code : List Insn) (start : Nat) : Prop where
  sizes : ∀ op w, runSegment code op 4 (start+465) w =
    .read 8 (op.plus (w 2) 544) fun x =>
    .read 8 (op.plus (w 2) 24) fun y =>
      let t := equalSizes w x y (op.plus x 0)
      if y < x then .tail (address (start+470)) t else .tail (address (start+469)) t
  right : ∀ op w, runSegment code op 1 (start+469) w =
    .tail (address (start+470)) (put w 13 (op.plus (w 10) 0))
  cost : ∀ op w, runSegment code op 4 (start+470) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := equalPriced op w left
      if left < t 13 then .tail (address (start+825)) t else .tail (address (start+474)) t
  debit : ∀ op w, runSegment code op 6 (start+474) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := equalPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        if w 12 ≠ w 10 then .tail (address (start+825)) t else .tail (address (start+480)) t
  empty : ∀ w, runSegment code rv 1 (start+480) w =
    if w 12 = 0 then .tail (address (start+637)) w else .tail (address (start+481)) w
  args : ∀ op w, runSegment code op 2 (start+481) w =
    .read 8 (op.plus (w 2) 536) fun p =>
    .read 8 (op.plus (w 2) 16) fun q =>
      .tail (address (start+483)) (put (put w 10 p) 11 q)
  target : Replay.callTarget code (start+483) = some (address 49155)
  result : ∀ op w, runSegment code op 2 (start+485) w =
    .tail (address (start+826)) (put w 10 (op.ltU (w 10) 1))
  matchEmpty : ∀ op w, runSegment code op 2 (start+637) w =
    .tail (address (start+826)) (put w 10 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp

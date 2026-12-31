import ExecVerifyEqualActive
import ExecPolicyPairEqualCode
import Link.Memory

/-! VERIFY_EQUAL uses the same length selection and meter arithmetic as
  EQUAL. Its comparison returns directly through the base epilogue. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

open PolicyOp.Pair

structure EqualCompare (code : List Insn) (start : Nat) : Prop where
  sizes : ∀ op w, runSegment code op 4 (start+317) w =
    .read 8 (op.plus (w 2) 536) fun x =>
    .read 8 (op.plus (w 2) 16) fun y =>
      let t := equalSizes w x y (op.plus x 0)
      if y < x then .tail (address (start+322)) t else .tail (address (start+321)) t
  right : ∀ op w, runSegment code op 1 (start+321) w =
    .tail (address (start+322)) (put w 13 (op.plus (w 10) 0))
  cost : ∀ op w, runSegment code op 4 (start+322) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := equalPriced op w left
      if left < t 13 then .tail (address (start+365)) t else .tail (address (start+326)) t
  debit : ∀ op w, runSegment code op 6 (start+326) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := equalPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        if w 12 ≠ w 10 then .tail (address (start+365)) t else .tail (address (start+332)) t
  empty : ∀ w, runSegment code rv 1 (start+332) w =
    if w 12 = 0 then .tail (address (start+496)) w else .tail (address (start+333)) w
  args : ∀ op w, runSegment code op 2 (start+333) w =
    .read 8 (op.plus (w 2) 528) fun p =>
    .read 8 (op.plus (w 2) 8) fun q =>
      .tail (address (start+335)) (put (put w 10 p) 11 q)
  target : Replay.callTarget code (start+335) = some (address 49155)
  result : ∀ op w, runSegment code op 2 (start+337) w =
    .tail (address (start+688)) (put w 10 (op.ltU (w 10) 1))
  matchEmpty : ∀ op w, runSegment code op 2 (start+496) w =
    .tail (address (start+688)) (put w 10 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp

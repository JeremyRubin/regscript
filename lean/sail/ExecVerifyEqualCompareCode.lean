import ExecVerifyEqualActive
import ExecPolicyPairEqualCode
import Link.Memory

/-! VERIFY_EQUAL uses the same length selection and meter arithmetic as
  EQUAL. Its comparison returns directly through the base epilogue. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

open PolicyOp.Pair

structure EqualCompare (code : List Insn) (start : Nat) : Prop where
  sizes : ∀ op w, runSegment code op 4 (start+286) w =
    .read 8 (op.plus (w 2) 544) fun x =>
    .read 8 (op.plus (w 2) 24) fun y =>
      let t := equalSizes w x y (op.plus x 0)
      if y < x then .tail (address (start+291)) t else .tail (address (start+290)) t
  right : ∀ op w, runSegment code op 1 (start+290) w =
    .tail (address (start+291)) (put w 13 (op.plus (w 10) 0))
  cost : ∀ op w, runSegment code op 4 (start+291) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := equalPriced op w left
      if left < t 13 then .tail (address (start+334)) t else .tail (address (start+295)) t
  debit : ∀ op w, runSegment code op 6 (start+295) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := equalPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 13)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        if w 12 ≠ w 10 then .tail (address (start+334)) t else .tail (address (start+301)) t
  empty : ∀ w, runSegment code rv 1 (start+301) w =
    if w 12 = 0 then .tail (address (start+491)) w else .tail (address (start+302)) w
  args : ∀ op w, runSegment code op 2 (start+302) w =
    .read 8 (op.plus (w 2) 536) fun p =>
    .read 8 (op.plus (w 2) 16) fun q =>
      .tail (address (start+304)) (put (put w 10 p) 11 q)
  target : Replay.callTarget code (start+304) = some (address 49155)
  result : ∀ op w, runSegment code op 2 (start+306) w =
    .tail (address (start+423)) (put w 10 (op.ltU (w 10) 1))
  matchEmpty : ∀ op w, runSegment code op 2 (start+491) w =
    .tail (address (start+423)) (put w 10 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp

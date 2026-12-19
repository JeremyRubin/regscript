import RegScript.CSource.Charge.Decode

namespace RegScript.CSource.Charge.Decode
open RestrictedC

def rounding : SizeExpr → Prop
  | .length | .width => True
  | .lit n => n = 1
  | .add a b | .sub a b | .div a b => rounding a ∧ rounding b

theorem units_round_trip (p : SizeExpr) (ok : rounding p) : units (unitsTree p) = some p := by
  change size p.tree = some p
  induction p with
  | length | width => rfl
  | lit k => obtain rfl : k = 1 := ok; rfl
  | add a b left right | sub a b left right | div a b left right =>
    obtain ⟨l,r⟩ : rounding a ∧ rounding b := ok
    simp only [SizeExpr.tree,size,left l,right r,bind,Option.bind_some,pure]

theorem statement_round_trip (sameType : Bool) (s : DebitStmt) :
    statement sameType (s.tree sameType) = some s := by
  cases s with
  | returnIfGreater f b => cases f <;> cases b <;> cases sameType <;> rfl
  | add f | sub f => cases f <;> cases sameType <;> rfl
  | ret b => cases b <;> rfl

/-- The full statement sequence is recovered, including any code
after a return. The two cast forms belong to different C ABIs. -/
theorem debit_round_trip (sameType : Bool) (body : List DebitStmt) :
    debit sameType (debitTree body sameType) = some body := by
  change (body.map (DebitStmt.tree sameType)).mapM (statement sameType) = some body
  induction body with
  | nil => rfl
  | cons s tail ih =>
    simp only [List.map_cons,List.mapM_cons,statement_round_trip,ih,bind,Option.bind_some,pure]

theorem debit_injective (sameType : Bool) {a b : List DebitStmt}
    (same : debitTree a sameType = debitTree b sameType) : a = b := by
  apply Option.some.inj
  rw [← debit_round_trip sameType a, ← debit_round_trip sameType b, same]

def byteUnits : RepeatTest → Prop
  | .nonempty => True
  | .debitUnits width => width = 8
  | .andThen a b => byteUnits a ∧ byteUnits b

theorem repeat_round_trip (p : RepeatTest) (ok : byteUnits p) :
    chargeRepeat (chargeRepeatTree p) = some p := by
  change test p.tree = some p
  induction p with
  | nonempty => rfl
  | debitUnits width => obtain rfl : width = 8 := ok; rfl
  | andThen a b left right =>
    obtain ⟨l,r⟩ : byteUnits a ∧ byteUnits b := ok
    simp only [RepeatTest.tree,test,left l,right r,bind,Option.bind_some,pure]

end RegScript.CSource.Charge.Decode

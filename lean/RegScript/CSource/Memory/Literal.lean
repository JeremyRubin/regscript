import RegScript.CSource.Clang.Equality
import RegScript.CompactTrees

namespace RegScript.CSource.LiteralRead
open RestrictedC (LiteralTest)

private def test : Tree → Option LiteralTest
  | .node "BinaryOperator <=:int" [_,_] => some .fits
  | .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" _] => some .take
  | .node "BinaryOperator &&:int" [first,second] =>
    return .andThen (← test first) (← test second)
  | _ => none

private def body : Tree → Option LiteralTest
  | .node _ [_,_,.node "CompoundStmt" [.node "ReturnStmt" [
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [value]]]] => test value
  | _ => none

def read (t : Tree) := (body t).filter fun p => t.same (p.tree false) || t.same (p.tree true)

private theorem inverse (p : LiteralTest) (sameType : Bool) :
    test (p.expr sameType) = some p := by
  induction p with
  | fits | take => rfl
  | andThen a b left right =>
    simp [LiteralTest.expr,test,left,right]

/-- Check the order of every short circuit and use the same ABI for
all width comparisons, casts and calls that discard a payload. -/
theorem read_iff (t : Tree) (p : LiteralTest) :
    read t = some p ↔ ∃ sameType, t = p.tree sameType := by
  simp only [read,Option.filter_eq_some_iff,Bool.or_eq_true,Tree.same_iff]
  constructor
  · intro h
    simpa only [Bool.exists_bool] using h.2
  · rintro ⟨abi,rfl⟩
    refine ⟨?_,by cases abi <;> simp⟩
    exact inverse p abi

end RegScript.CSource.LiteralRead

import RegScript.CSource.Clang.Equality
import RegScript.DequeTrees

namespace RegScript.CSource.BankAddress
open RestrictedC (IndexExpr IndexProgram OffsetExpr slotTree)

set_option maxRecDepth 8192

/- The inverse must recover every expression, including operand order.
Require exact agreement with the complete typed tree before returning
the result. This checks the surrounding declarations and all references. -/
private def indexExpr : Tree → Option IndexExpr
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [term] =>
    match term with
    | .node "MemberExpr ->first:const uint32_t" [_] => some .first
    | .node "MemberExpr ->capacity:const uint32_t" [_] => some .capacity
    | .node "DeclRefExpr ParmVarDecl forward:uint32_t" [] => some .forward
    | .node "DeclRefExpr VarDecl index:uint32_t" [] => some .index
    | _ => none
  | .node "BinaryOperator +:uint32_t" [x,y] => return .add (← indexExpr x) (← indexExpr y)
  | .node "BinaryOperator -:uint32_t" [x,y] => return .sub (← indexExpr x) (← indexExpr y)
  | .node "ConditionalOperator:uint32_t" [.node "BinaryOperator <:int" [x,y],a,b] =>
    return .ifLt (← indexExpr x) (← indexExpr y) (← indexExpr a) (← indexExpr b)
  | _ => none

private def offsetExpr : Tree → Option OffsetExpr
  | .node "BinaryOperator +:uint8_t *" [.node "ImplicitCastExpr LValueToRValue:uint8_t *" [_],_] =>
    some .offset
  | .node "CallExpr:uint32_t" _ => some .index
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [_] => some .stride
  | .node "BinaryOperator +:uint8_t *" [x,y] => return .add (← offsetExpr x) (← offsetExpr y)
  | .node "BinaryOperator *:unsigned int" [x,y] => return .mul (← offsetExpr x) (← offsetExpr y)
  | _ => none

private def indexBody : Tree → Option IndexProgram
  | .node _ [_,_,.node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl index:uint32_t" [init]],
      .node "ReturnStmt" [result]]] => return ⟨← indexExpr init,← indexExpr result⟩
  | _ => none

private def slotBody : Tree → Option OffsetExpr
  | .node _ [_,_,_,.node "CompoundStmt" [.node "ReturnStmt" [expr]]] => offsetExpr expr
  | _ => none

def readIndex (t : Tree) := (indexBody t).filter fun p => t.same p.tree
def readSlot (t : Tree) := (slotBody t).filter fun p => t.same (slotTree p)

private theorem index_round_trip (e : IndexExpr) : indexExpr e.tree = some e := by
  induction e with
  | add a b ha hb =>
    change (do return IndexExpr.add (← indexExpr a.tree) (← indexExpr b.tree)) = _
    rw [ha,hb]; rfl
  | sub a b ha hb =>
    change (do return IndexExpr.sub (← indexExpr a.tree) (← indexExpr b.tree)) = _
    rw [ha,hb]; rfl
  | ifLt a b x y ha hb hx hy =>
    change (do
      return IndexExpr.ifLt (← indexExpr a.tree) (← indexExpr b.tree)
        (← indexExpr x.tree) (← indexExpr y.tree)) = _
    rw [ha,hb,hx,hy]; rfl
  | _ => rfl

private theorem slot_round_trip (e : OffsetExpr) : offsetExpr e.tree = some e := by
  induction e with
  | add a b ha hb =>
    have step : offsetExpr (OffsetExpr.add a b).tree =
        (do return .add (← offsetExpr a.tree) (← offsetExpr b.tree)) := by cases a <;> rfl
    rw [step, ha, hb]; rfl
  | mul a b ha hb =>
    change (do return OffsetExpr.mul (← offsetExpr a.tree) (← offsetExpr b.tree)) = _
    rw [ha,hb]; rfl
  | _ => rfl

theorem index_iff (t : Tree) (p : IndexProgram) : readIndex t = some p ↔ t = p.tree := by
  simp only [readIndex, Option.filter_eq_some_iff, Tree.same_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  rw [h]
  change (do return IndexProgram.mk (← indexExpr p.init.tree) (← indexExpr p.result.tree)) = _
  rw [index_round_trip, index_round_trip]; rfl

theorem slot_iff (t : Tree) (p : OffsetExpr) : readSlot t = some p ↔ t = slotTree p := by
  simp only [readSlot, Option.filter_eq_some_iff, Tree.same_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  rw [h]
  exact slot_round_trip p

end RegScript.CSource.BankAddress

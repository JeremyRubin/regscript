import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.MemoryTrees

namespace RegScript.CSource.Destination
open RestrictedC (WriteProgram)

private def flag : Tree → Option Bool
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []] => some false
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []] => some true
  | _ => none

private def fields (write push : Tree) : Option WriteProgram := do
  let .node _ [_,_,_,.node "CompoundStmt" [.node "IfStmt" [_,
    .node "ReturnStmt" [.node "CallExpr:_Bool" [_,_,alt,_]]],_,_]] := write | none
  let .node _ [_,_,_,.node "CompoundStmt" [.node "IfStmt" [_,.node "ReturnStmt" [
    .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator &&:int" [_,
      .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [_,_,
        .node "ImplicitCastExpr IntegralCast:unsigned int" [bank],_,overwrite]]]]]],_,_,_,_,_]] :=
    push | none
  return ⟨← flag alt, ← Tree.literal "int" bank, ← flag overwrite⟩

/-- Recover both ends of the call. The remaining checks include the
short circuit on alt and the order of the stack side effects. -/
def read (write push : Tree) :=
  (fields write push).filter fun p => write.same p.writeTree && push.same p.pushTree

theorem sound {write push : Tree} {p : WriteProgram} (ok : read write push = some p) :
    write = p.writeTree ∧ push = p.pushTree := by
  simpa only [Bool.and_eq_true,Tree.same_iff] using (Option.filter_eq_some_iff.mp ok).2

deriving instance DecidableEq for WriteProgram

theorem round_trip (p : WriteProgram) (bounded : p.bank < 64) :
    read p.writeTree p.pushTree = some p := by
  have all : ∀ (a o : Bool) (i : Fin 64), let q := WriteProgram.mk a i.val o
      fields q.writeTree q.pushTree = some q := by decide +kernel
  have parsed : fields p.writeTree p.pushTree = some p := all p.alt p.overwrite ⟨p.bank,bounded⟩
  simp [read,parsed]

end RegScript.CSource.Destination

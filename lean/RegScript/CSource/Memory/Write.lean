import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.MemoryTrees

namespace RegScript.CSource.Destination
open RestrictedC (WriteProgram)

private def flag : Tree → Option Bool
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []] => some false
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []] => some true
  | _ => none

private def fields (write : Tree) : Option WriteProgram := do
  let .node _ [_,_,_,.node "CompoundStmt" [.node "IfStmt" [_,
    .node "ReturnStmt" [.node "CallExpr:_Bool" [_,_,
      .node "ImplicitCastExpr IntegralCast:unsigned int" [bank],_,overwrite]]],_,_]] := write | none
  return ⟨← Tree.literal "int" bank, ← flag overwrite⟩

/-- Recover the default bank and overwrite flag, then check the complete
destination dispatch including both register bounds. -/
def read (write : Tree) :=
  (fields write).filter fun p => write.same p.writeTree

theorem sound {write : Tree} {p : WriteProgram} (ok : read write = some p) :
    write = p.writeTree := by
  simpa only [Tree.same_iff] using (Option.filter_eq_some_iff.mp ok).2

deriving instance DecidableEq for WriteProgram

theorem round_trip (p : WriteProgram) (bounded : p.bank < 64) :
    read p.writeTree = some p := by
  have all : ∀ (o : Bool) (i : Fin 64), let q := WriteProgram.mk i.val o
      fields q.writeTree = some q := by decide +kernel
  have parsed : fields p.writeTree = some p := all p.overwrite ⟨p.bank,bounded⟩
  simp [read,parsed]

end RegScript.CSource.Destination

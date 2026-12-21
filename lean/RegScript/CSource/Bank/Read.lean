import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.DequeTrees

namespace RegScript.CSource.BankRead
open RestrictedC (BankRead BankSelector dequeReadProgram selectorProgram)

set_option maxRecDepth 8192

private def price : Tree → Option BankRead
  | .node "CallExpr:_Bool" _ => some .peek
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator &&:int" [
      .node "ImplicitCastExpr IntegralCast:int" [prior],
      .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [_,_,
        .node "CallExpr:size_t" [_,_,.node "ImplicitCastExpr IntegralCast:size_t" [unit]]]]]] =>
    return .charge (← price prior) (← Tree.literal "int" unit)
  | _ => none

private def readBody : Tree → Option BankRead
  | .node _ [_,_,_,_,.node "CompoundStmt" [.node "ReturnStmt" [v]]] => price v
  | _ => none

private def fields (t : Tree) : Option BankSelector := do
  let .node _ [_,_,_,.node "CompoundStmt" [id,mode,direct,_,_,_,relative]] := t | none
  let .node "DeclStmt" [.node "VarDecl id:unsigned int" [
    .node "BinaryOperator >>:unsigned int" [.node "BinaryOperator -:unsigned int" [_,base],shift]]] :=
    id | none
  let .node "DeclStmt" [.node "VarDecl mode:unsigned int" [
    .node "BinaryOperator &:unsigned int" [_,mask]]] := mode | none
  let .node "IfStmt" [.node "BinaryOperator <=:int" [_,
    .node "ImplicitCastExpr IntegralCast:unsigned int" [limit]],_] := direct | none
  let .node "ReturnStmt" [.node "CallExpr:_Bool" [_,_,_,
    .node "ImplicitCastExpr IntegralCast:uint64_t" [.node "ConditionalOperator:uint32_t" [
      .node "BinaryOperator ==:int" [_,.node "ImplicitCastExpr IntegralCast:unsigned int" [newest]],
      _,_]],_]] := relative | none
  return ⟨← Tree.literal "unsigned int" base, ← Tree.literal "int" shift,
    ← Tree.literal "unsigned int" mask, ← Tree.literal "int" limit, ← Tree.literal "int" newest⟩

def read (t : Tree) := (readBody t).filter fun p => t.same p.tree
def selector (t : Tree) := (fields t).filter fun p => t.same p.tree

theorem read_sound {t : Tree} {p : BankRead} (ok : read t = some p) : t = p.tree :=
  (Tree.same_iff ..).mp (Option.filter_eq_some_iff.mp ok).2

theorem selector_sound {t : Tree} {p : BankSelector} (ok : selector t = some p) : t = p.tree :=
  (Tree.same_iff ..).mp (Option.filter_eq_some_iff.mp ok).2

deriving instance DecidableEq for BankRead, BankSelector

theorem read_round_trip : read dequeReadProgram.tree = some dequeReadProgram := by
  have parsed : readBody dequeReadProgram.tree = some dequeReadProgram := by decide +kernel
  simp [read,parsed]

theorem selector_round_trip : selector selectorProgram.tree = some selectorProgram := by
  have parsed : fields selectorProgram.tree = some selectorProgram := by decide +kernel
  simp [selector,parsed]

end RegScript.CSource.BankRead

import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.CompactTrees

namespace RegScript.CSource.CompactRead
open RestrictedC (CompactABI CompactLimit CompactProgram compactProgram)

private def minimum : Tree → Option CompactLimit
  | .node _ [.node "BinaryOperator ==:int" [_,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]],
      yes,no] => return .forWidth (← Tree.literal "int" n) (← minimum yes) (← minimum no)
  | .node _ [_,bits] => .power <$> Tree.literal "int" bits
  | .node _ [n] => .literal32 <$> Tree.literal "unsigned int" n
  | t@(.node _ []) => .literal64 <$> (Tree.literal "unsigned long" t <|>
      Tree.literal "unsigned long long" t)
  | _ => none

private def fields (t : Tree) : Option CompactProgram := do
  let .node _ [_,_,.node "CompoundStmt" [_,_,small,width,_,_,init,loop,_,done]] := t | none
  let .node "IfStmt" [.node "BinaryOperator <:int" [_,marker],_] := small | none
  let .node "DeclStmt" [.node "VarDecl width:unsigned int" [
    .node "BinaryOperator <<:unsigned int" [base,_]]] := width | none
  let .node "DeclStmt" [.node "VarDecl value:uint64_t" [
    .node "ImplicitCastExpr IntegralCast:uint64_t" [initial]]] := init | none
  let .node "ForStmt" [_,_,_,_,.node "CompoundAssignOperator |=:uint64_t" [_,.node
    "BinaryOperator <<:uint64_t" [_,.node "BinaryOperator *:unsigned int" [
      .node "ImplicitCastExpr IntegralCast:unsigned int" [stride],_]]]] := loop | none
  let .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
    .node "BinaryOperator >=:int" [_,limit]]] := done | none
  return ⟨← Tree.literal "int" marker,← Tree.literal "unsigned int" base,
    ← Tree.literal "int" initial,← Tree.literal "int" stride,← minimum limit⟩

private def targets : List CompactABI := [.ul,.ull,.ilp32]

/-- The width promotion at rs_take and the integer suffixes throughout
the minimum expression must be explained by one target ABI. -/
def read (t : Tree) := (fields t).filter fun p => targets.any fun abi => t.same (p.tree abi)

theorem sound {t : Tree} {p : CompactProgram} (ok : read t = some p) : ∃ abi, t = p.tree abi := by
  obtain ⟨abi,_,same⟩ := List.any_eq_true.mp (Option.filter_eq_some_iff.mp ok).2
  exact ⟨abi,(Tree.same_iff ..).mp same⟩

deriving instance DecidableEq for CompactLimit, CompactProgram

theorem round_trip (abi : CompactABI) :
    read (compactProgram.tree abi) = some compactProgram := by
  have parsed : fields (compactProgram.tree abi) = some compactProgram := by
    cases abi <;> decide +kernel
  simp only [read,Option.filter_eq_some_iff,List.any_eq_true,Tree.same_iff]
  exact ⟨parsed,abi,by cases abi <;> simp [targets],rfl⟩

end RegScript.CSource.CompactRead

import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.MemoryTrees

namespace RegScript.CSource.SegmentRead
open RestrictedC (SegmentProgram segmentProgram)

private def fields (append loop : Tree) : Option SegmentProgram := do
  let .node _ [_,_,_,_,.node "CompoundStmt" [.node "IfStmt" [range,group,_],_]] := append | none
  let .node "BinaryOperator &&:int" [.node "BinaryOperator >=:int" [_,lo],
    .node "BinaryOperator <=:int" [_,hi]] := range | none
  let .node "CompoundStmt" [_,.node "IfStmt" [_,.node "CompoundStmt" [_,decl,_,_,_,_]],_,_,_] :=
    group | none
  let .node "DeclStmt" [.node "VarDecl bank:DequeBank *" [.node "UnaryOperator &:DequeBank *" [
    .node "ArraySubscriptExpr:DequeBank" [_,bank]]]] := decl | none
  let .node _ [_,_,_,_,_,.node "CompoundStmt" [start,_,_,_,finish]] := loop | none
  let .node "IfStmt" [.node "BinaryOperator ||:int" [
    .node "BinaryOperator >:int" [_,.node "ImplicitCastExpr IntegralCast:unsigned int" [limit]],_],_] := start | none
  let .node "ReturnStmt" [.node "CallExpr:_Bool" [_,_,.node "CallExpr:size_t" [_,_,
    .node "ImplicitCastExpr IntegralCast:size_t" [unit]]]] := finish | none
  return ⟨← Tree.literal "int" lo, ← Tree.literal "int" hi, ← Tree.literal "int" bank,
    ← Tree.literal "int" limit, ← Tree.literal "int" unit⟩

/-- Both append guards have to agree with the loop bound. Both debits
must have the same unit, including the one after selector expansion. -/
def read (append loop : Tree) := (fields append loop).filter fun p =>
  loop.same p.loopTree && (append.same (p.appendTree false) || append.same (p.appendTree true))

theorem sound {append loop : Tree} {p : SegmentProgram} (ok : read append loop = some p) :
    loop = p.loopTree ∧ ∃ size32, append = p.appendTree size32 := by
  simpa [Bool.exists_bool] using (Option.filter_eq_some_iff.mp ok).2

deriving instance DecidableEq for SegmentProgram

theorem round_trip (size32 : Bool) :
    read (segmentProgram.appendTree size32) segmentProgram.loopTree = some segmentProgram := by
  have parsed : fields (segmentProgram.appendTree size32) segmentProgram.loopTree =
      some segmentProgram := by cases size32 <;> decide +kernel
  cases size32 <;> simp [read,parsed]

end RegScript.CSource.SegmentRead

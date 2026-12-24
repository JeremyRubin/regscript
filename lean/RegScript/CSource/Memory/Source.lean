import RegScript.CSource.Memory.Byte
import RegScript.CSource.Clang.Equality
import RegScript.OperandTrees

namespace RegScript.CSource.SourceTable
open RestrictedC (SourceRule SourceProgram sourceProgram)
set_option maxRecDepth 8192

private def bounds : Tree → Option (Nat × Nat)
  | .node "BinaryOperator &&:int" [.node "BinaryOperator >=:int" [_,lo],
      .node "BinaryOperator <=:int" [_,hi]] => return (← Tree.literal "int" lo,← Tree.literal "int" hi)
  | _ => none

private def rule (test action : Tree) : Option SourceRule := do
  match test with
  | .node "BinaryOperator &&:int" [.node "BinaryOperator ==:int" [_,n],_] =>
    return .ordinal (← Tree.literal "int" n)
  | .node "BinaryOperator &&:int" [range,.node "ImplicitCastExpr LValueToRValue:Deques *" [_]] =>
    let (lo,hi) ← bounds range
    return .bank lo hi
  | _ =>
    let (lo,hi) ← bounds test
    let .node "BinaryOperator =:RsSpan" [_,.node "ImplicitCastExpr LValueToRValue:RsSpan" [
      .node "CompoundLiteralExpr:RsSpan" [.node "InitListExpr:RsSpan" [data,_]]]] := action | none
    match data with
    | .node "BinaryOperator +:const uint8_t *" [_,_] => return .small lo hi
    | .node "ImplicitCastExpr ArrayToPointerDecay:const uint8_t *" [_] => return .zeros lo hi
    | _ => none

private def chain : Tree → Option (List SourceRule)
  | .node "ReturnStmt" [_] => some []
  | .node "IfStmt" [test,thenArm,rest] => return (← rule test thenArm) :: (← chain rest)
  | _ => none

/-- Clang gives the zero-filled array one filler node. Its declared
extent is in the type and cannot be inferred from the initializer. -/
private def extent (tag : String) : Option Nat := do
  let digits := (tag.toList.drop "VarDecl static zeros:const uint8_t[".length).takeWhile Char.isDigit
  let n := digits.foldl (fun x c => 10*x + (c.toNat - '0'.toNat)) 0
  guard (tag == s!"VarDecl static zeros:const uint8_t[{n}]")
  return n

private def fields : Tree → Option SourceProgram
  | .node _ [_,_,_,.node "CompoundStmt" [
      .node "DeclStmt" [.node _ [.node _ values]],.node "DeclStmt" [.node zero [_]],_,_,rules,_]] =>
    return ⟨← values.mapM Memory.byte,← extent zero,← chain rules⟩
  | _ => none

def read (t : Tree) := (fields t).filter fun p => t.same (p.tree false) || t.same (p.tree true)

theorem sound {t : Tree} {p : SourceProgram} (ok : read t = some p) :
    ∃ size32, t = p.tree size32 := by
  simpa [Bool.exists_bool] using (Option.filter_eq_some_iff.mp ok).2

deriving instance DecidableEq for SourceRule, SourceProgram

set_option maxHeartbeats 600000 in
theorem round_trip (size32 : Bool) : read (sourceProgram.tree size32) = some sourceProgram := by
  have parsed : fields (sourceProgram.tree size32) = some sourceProgram := by
    cases size32 <;> decide +kernel
  cases size32 <;> simp [read, parsed]

end RegScript.CSource.SourceTable

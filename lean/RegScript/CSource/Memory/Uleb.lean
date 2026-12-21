import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.ReaderTrees

namespace RegScript.CSource.UlebRead
open RestrictedC (ReaderProgram Body Test Scalar Digit Comparison uleb32)

/-- Only the promoted byte, unsigned shift counter, truncation to
uint32_t and the two digit operations occur in the reader. -/
private def expr : Tree → Option (Scalar Digit)
  | .node "ImplicitCastExpr IntegralCast:int" [_] => some (.var .byte)
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [_] => some (.var .shift)
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [n] => expr n
  | .node "CStyleCastExpr IntegralCast:uint32_t" [x] => .to32 <$> expr x
  | .node "BinaryOperator &:int" [x,y] => return .bin .band (← expr x) (← expr y)
  | .node "BinaryOperator <<:uint32_t" [x,y] => return .bin .shl (← expr x) (← expr y)
  | t => .lit <$> Tree.literal "int" t

private def compare : String → Option Comparison
  | "BinaryOperator ==:int" => some .eq
  | "BinaryOperator !=:int" => some .ne
  | "BinaryOperator >:int" => some .gt
  | "BinaryOperator <:int" => some .lt
  | _ => none

private def test : Tree → Option (Test Digit)
  | .node "BinaryOperator &&:int" [x,y] => return .both (← test x) (← test y)
  | .node op [x,y] => return .cmp (← compare op) (← expr x) (← expr y)
  | _ => none

mutual
  private def block : Tree → Option Body
    | .node "CompoundStmt" code => body code
    | _ => none

  private def body : List Tree → Option Body
    | [.node "BinaryOperator =:uint32_t" _,.node "ReturnStmt" _] => some .accept
    | [.node "IfStmt" [cond,branch]] => return .whenTrue (← test cond) (← block branch)
    | .node "IfStmt" [cond,.node "ReturnStmt" _] :: rest =>
      return .rejectIf (← test cond) (← body rest)
    | .node "CompoundAssignOperator |=:uint32_t" [_,bits] :: rest =>
      return .insert (← expr bits) (← body rest)
    | _ => none
end

private def fields (t : Tree) : Option ReaderProgram := do
  let .node _ [_,_,.node "CompoundStmt" [init,.node "ForStmt" [start,_,stop,step,
    .node "CompoundStmt" (_::_::code)],_]] := t | none
  let .node "DeclStmt" [.node "VarDecl value:uint32_t" [
    .node "ImplicitCastExpr IntegralCast:uint32_t" [initial]]] := init | none
  let .node "DeclStmt" [.node "VarDecl shift:unsigned int" [
    .node "ImplicitCastExpr IntegralCast:unsigned int" [first]]] := start | none
  let .node "BinaryOperator <=:int" [_,.node "ImplicitCastExpr IntegralCast:unsigned int" [last]] :=
    stop | none
  let .node "CompoundAssignOperator +=:unsigned int" [_,
    .node "ImplicitCastExpr IntegralCast:unsigned int" [inc]] := step | none
  return ⟨← Tree.literal "int" initial,← Tree.literal "int" first,← Tree.literal "int" last,
    ← Tree.literal "int" inc,← body code⟩

/-- Recheck every cast, variable reference, reader call and return,
including the failure return reached after the last loop iteration. -/
def read (t : Tree) := (fields t).filter fun p => t.same p.tree

theorem sound {t : Tree} {p : ReaderProgram} (ok : read t = some p) : t = p.tree :=
  (Tree.same_iff ..).mp (Option.filter_eq_some_iff.mp ok).2

deriving instance DecidableEq for RestrictedC.Op, Comparison, Digit, Scalar, Test, Body, ReaderProgram

theorem round_trip : read uleb32.tree = some uleb32 := by
  have parsed : fields uleb32.tree = some uleb32 := by decide +kernel
  simp [read,parsed]

end RegScript.CSource.UlebRead

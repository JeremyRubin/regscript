import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.DequeTrees

namespace RegScript.CSource.DeclaredBanks.RingCode
open RestrictedC (RingPosition RingProgram ringProgram)

set_option maxRecDepth 8192

private def position : Tree → Option RingPosition
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [_] => some .append
  | .node "ImplicitCastExpr IntegralCast:uint32_t" [n] => return .oldest (← Tree.literal "int" n)
  | .node "BinaryOperator -:uint32_t" [_,.node "ImplicitCastExpr IntegralCast:uint32_t" [n]] =>
    return .newest (← Tree.literal "int" n)
  | .node "BinaryOperator -:uint32_t" [.node "BinaryOperator -:uint32_t" [_,
      .node "ImplicitCastExpr IntegralCast:uint32_t" [n]],.node "CStyleCastExpr IntegralCast:uint32_t" [_]] =>
    return .age (← Tree.literal "int" n)
  | _ => none

private def atValue : Tree → Option Tree
  | .node "BinaryOperator =:RsSpan" [_,.node "CallExpr:RsSpan" [_,_,_,index]] => some index
  | _ => none

private def pushArgs : Tree → Option (RingPosition × Nat)
  | .node _ [_,_,_,_,.node "CompoundStmt" [_,_,.node "IfStmt" [
      .node "BinaryOperator ||:int" [_,.node "UnaryOperator !:int" [
        .node "CallExpr:_Bool" [_,_,_,dest,_]]],_],
      .node "IfStmt" [_,_,.node "BinaryOperator =:uint32_t" [_,.node "CallExpr:uint32_t" [_,_,
        .node "ImplicitCastExpr IntegralCast:uint32_t" [step]]]],_]] =>
    return (← position dest,← Tree.literal "int" step)
  | _ => none

private def operands (push pop peek : Tree) : Option RingProgram := do
  let (dest,step) ← pushArgs push
  let .node _ [_,_,_,_,.node "CompoundStmt" [_,_,take,_,_,_]] := pop | none
  let .node "ConditionalOperator:uint32_t" [_,a,b] ← atValue take | none
  let .node _ [_,_,_,_,.node "CompoundStmt" [_,_,get,_]] := peek | none
  return ⟨dest,← position a,← position b,← position (← atValue get),step⟩

/-- In particular the wrap step read from push must also be used by pop. -/
def read (push pop peek : Tree) : Option RingProgram :=
  (operands push pop peek).filter fun p =>
    push.same p.pushTree && pop.same p.popTree && peek.same p.peekTree

theorem sound {push pop peek : Tree} {p : RingProgram} (ok : read push pop peek = some p) :
    push = p.pushTree ∧ pop = p.popTree ∧ peek = p.peekTree := by
  simpa only [Bool.and_eq_true,Tree.same_iff,and_assoc] using (Option.filter_eq_some_iff.mp ok).2

deriving instance DecidableEq for RingPosition, RingProgram

theorem round_trip : read ringProgram.pushTree ringProgram.popTree ringProgram.peekTree =
    some ringProgram := by
  have parsed : operands ringProgram.pushTree ringProgram.popTree ringProgram.peekTree =
      some ringProgram := by decide +kernel
  simp [read, parsed]

end RegScript.CSource.DeclaredBanks.RingCode

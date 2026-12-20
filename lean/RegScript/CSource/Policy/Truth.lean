import RegScript.CSource.Value.Operands
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.PolicyTruth
open ValueOperand RestrictedC.Verifier

private def span := param "a" "RsSpan"
private def index := loaded "i" "size_t"

private def current : Tree → Option Unit
  | .node "ImplicitCastExpr IntegralCast:int" [b] => do guard (index (← byteAt span b))
  | _ => none

/-- Both reads use the checked index. Only the last nonzero byte
may be ignored, and only if it is the sign bit alone. -/
def decode : Tree → Option UInt8
  | .node "FunctionDecl static truth:_Bool (RsSpan)" [
      .node "ParmVarDecl a:RsSpan" [],.node "CompoundStmt" [loop,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 0:int" []]]]] => do
    let .node "CompoundStmt" [.node "IfStmt" [.node "BinaryOperator &&:int" [a,
        .node "BinaryOperator ||:int" [.node "BinaryOperator <:int" [
          .node "BinaryOperator +:size_t" [i,n],len],.node "BinaryOperator !=:int" [b,mask]]],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] ← counted (length span) loop | none
    current a
    current b
    guard (index i && (← size n) == 1 && length span len)
    return (← number mask).toUInt8
  | _ => none

theorem decoded : (decode Policy.importedTruth).isSome = true := by rfl
def sign := (decode Policy.importedTruth).get decoded

theorem round_trip : decode (Policy.truth.tree false) = some sign := by
  rw [← Policy.truth_source]
  exact (Option.some_get decoded).symm

theorem mask : sign = 128 := by rfl

end RegScript.CSource.PolicyTruth

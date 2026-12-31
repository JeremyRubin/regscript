import RegScript.CSource.Value.Inverse
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.PolicyTruth
open ValueOperand RestrictedC.Verifier

private def span := param "a" "RsSpan"
private def index := loaded "i" "size_t"

/-- The loop accepts any nonzero byte, including a terminal 0x80. -/
private def extract : Tree → Option Unit
  | .node "FunctionDecl static truth:_Bool (RsSpan)" [
      .node "ParmVarDecl a:RsSpan" [],.node "CompoundStmt" [
        .node "IfStmt" [.node "BinaryOperator &&:int" [n,.node "ImplicitCastExpr IntegralCast:int" [first]],
          .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
            [.node "IntegerLiteral 1:int" []]]],
        .node "DeclStmt" [.node "VarDecl bits:uint8_t" [.node "ImplicitCastExpr IntegralCast:uint8_t"
          [.node "IntegerLiteral 0:int" []]]],loop,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
          .node "BinaryOperator !=:int" [.node "ImplicitCastExpr IntegralCast:int" [bits],
            .node "IntegerLiteral 0:int" []]]]]] => do
    guard (length span n && loaded "bits" "uint8_t" bits)
    let .node "IntegerLiteral 0:int" [] ← byteAt span first | none
    let .node "CompoundAssignOperator |= [int,int]:uint8_t" [
        .node "DeclRefExpr VarDecl bits:uint8_t" [],.node "ImplicitCastExpr IntegralCast:int" [value]] ←
      counted (length span) loop | none
    guard (index (← byteAt span value))
  | _ => none

def decode := decodeHandler extract (fun _ => Policy.truth)

theorem decoded : (decode Policy.importedTruth).isSome = true := by rfl

theorem round_trip : decode (Policy.truth.tree false) = some () := by rfl

theorem decode_iff (tree : Tree) :
    decode tree = some () ↔ tree = Policy.truth.tree false :=
  decodeHandler.unique round_trip

end RegScript.CSource.PolicyTruth

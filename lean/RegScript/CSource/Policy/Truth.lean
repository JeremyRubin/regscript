import RegScript.CSource.Value.Inverse
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.PolicyTruth
open ValueOperand RestrictedC.Verifier

private def span := param "a" "RsSpan"
private def index := loaded "i" "size_t"

private def current : Tree → Option Unit
  | .node "ImplicitCastExpr IntegralCast:int" [b] => do guard (index (← byteAt span b))
  | _ => none

/-- Both reads use the checked index. The packed branch accepts every nonzero byte.
The flat branch also tests for a terminal sign bit. -/
private def extract : Tree → Option UInt8
  | .node "FunctionDecl static truth:_Bool (RsSpan, _Bool)" [
      .node "ParmVarDecl a:RsSpan" [],.node "ParmVarDecl packed:_Bool" [],.node "CompoundStmt" [loop,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 0:int" []]]]] => do
    let .node "CompoundStmt" [.node "IfStmt" [.node "BinaryOperator &&:int" [a,
        .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [_,.node "BinaryOperator <:int" [
          .node "BinaryOperator +:size_t" [i,n],len]],.node "BinaryOperator !=:int" [b,mask]]],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] ← counted (length span) loop | none
    current a
    current b
    guard (index i && (← size n) == 1 && length span len)
    return (← number mask).toUInt8
  | _ => none

def decode := decodeHandler extract Policy.truthHandler

theorem decoded : (decode Policy.importedTruth).isSome = true := by rfl
def sign := (decode Policy.importedTruth).get decoded

theorem emitted : Policy.truthHandler sign = Policy.truth := by rfl

theorem decode_iff (tree : Tree) (mask : UInt8)
    (literal : readLiteral mask.toNat = some mask.toNat) :
    decode tree = some mask ↔ tree = (Policy.truthHandler mask).tree false := by
  apply decodeHandler.exact_iff
  simp only [Policy.truthHandler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do return (← readLiteral mask.toNat).toUInt8) = some mask
  simp only [literal,bind,pure,Option.bind_some,Nat.toUInt8,UInt8.ofNat_toNat]

theorem round_trip : decode (Policy.truth.tree false) = some sign := by
  rw [← Policy.truth_source]
  exact (Option.some_get decoded).symm

theorem mask : sign = 128 := by rfl

end RegScript.CSource.PolicyTruth

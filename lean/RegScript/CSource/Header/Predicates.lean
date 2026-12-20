import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.HeaderPredicate
open RestrictedC.Verifier.Walk

def kind : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node "DeclRefExpr ParmVarDecl kind:unsigned int" []] =>
    true
  | _ => false

/-- Each label must fall through to the same true return. The default
is a separate statement, outside the chain of nested labels. -/
private def labels : Tree → Option (List String)
  | .node "CaseStmt" [.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "ConstantExpr:int" [.node decl []]],rest] => do
    return decl :: (← labels rest)
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 1:int" []]] => some []
  | _ => none

def zero : Tree → Option (List String)
  | .node "FunctionDecl static requires_zero_destination:_Bool (unsigned int)" [
      .node "ParmVarDecl kind:unsigned int" [],.node "CompoundStmt" [
        .node "SwitchStmt" [k,.node "CompoundStmt" [cases,.node "DefaultStmt" [
          .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
            [.node "IntegerLiteral 0:int" []]]]]]]] => do
    guard (kind k)
    labels cases
  | _ => none

private def test (resolve : String → Option Nat) : Tree → Option (Nat → Bool)
  | .node "BinaryOperator ||:int" [a,b] => do
    let left ← test resolve a
    let right ← test resolve b
    return fun k => left k || right k
  | .node "BinaryOperator &&:int" [a,b] => do
    let left ← test resolve a
    let right ← test resolve b
    return fun k => left k && right k
  | .node op [x,.node "ImplicitCastExpr IntegralCast:unsigned int" [.node decl []]] => do
    guard (kind x)
    let value ← resolve decl
    match op with
    | "BinaryOperator ==:int" => return fun k => decide (k = value)
    | "BinaryOperator >=:int" => return fun k => decide (value ≤ k)
    | "BinaryOperator <=:int" => return fun k => decide (k ≤ value)
    | _ => none
  | _ => none

def marker (resolve : String → Option Nat) : Tree → Option (Nat → Bool)
  | .node "FunctionDecl static is_deque_policy_marker:_Bool (unsigned int)" [
      .node "ParmVarDecl kind:unsigned int" [],.node "CompoundStmt" [
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [expr]]]] =>
    test resolve expr
  | _ => none

theorem zero_round_trip : zero (requiresZeroDestination.tree false) = zero importedRequiresZeroDestination :=
  congrArg zero requires_zero_destination_source.symm

theorem marker_round_trip (resolve : String → Option Nat) :
    marker resolve (isDequePolicyMarker.tree false) = marker resolve importedIsDequePolicyMarker :=
  congrArg (marker resolve) is_deque_policy_marker_source.symm

end RegScript.CSource.HeaderPredicate

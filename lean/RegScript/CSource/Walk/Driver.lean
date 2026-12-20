import RegScript.CSource.Walk.Calls
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.Walk
open Driver (StartBody Loop ReturnExpr)
open RestrictedC.Verifier.Walk (importedStartWalk importedWalk)

set_option maxRecDepth 8192

/-- Decode the initializer in store order. The compound literal supplies
the program span and the reader position. The nested assignment writes
the same number of live loops and frames without touching either array. -/
def decodeStart : Tree → Option StartBody
  | .node "FunctionDecl static inline start_walk:void (WalkState *, RsSpan)" [
      .node "ParmVarDecl s:WalkState *" [],.node "ParmVarDecl program:RsSpan" [],
      .node "CompoundStmt" [
        .node "BinaryOperator =:Reader" [.node "MemberExpr ->reader:Reader" [a],
          .node "ImplicitCastExpr LValueToRValue:Reader" [.node "CompoundLiteralExpr:Reader"
            [.node "InitListExpr:Reader" [wire,.node "ImplicitCastExpr IntegralCast:size_t" [pos]]]]],
        .node "BinaryOperator =:unsigned int" [.node "MemberExpr ->depth:unsigned int" [b],
          .node "BinaryOperator =:unsigned int" [.node "MemberExpr ->loops:unsigned int" [c],
            .node "ImplicitCastExpr IntegralCast:unsigned int" [count]]],
        .node "BinaryOperator =:_Bool" [.node "MemberExpr ->definition:_Bool" [d],
          .node "ImplicitCastExpr IntegralToBoolean:_Bool" [flag]]]] => do
    guard (stateArg a && stateArg b && stateArg c && stateArg d && program wire)
    return ⟨(← bit pos).toNat.toUInt64,(← bit count).toNat.toUInt32,← bit flag⟩
  | _ => none

private def returning : Tree → Option ReturnExpr
  | .node "ImplicitCastExpr LValueToRValue:Outcome"
      [.node "DeclRefExpr VarDecl outcome:Outcome" []] => some .outcome
  | .node "ImplicitCastExpr IntegralCast:Outcome" [value] => (outcome value).map .constant
  | _ => none

private def condition : Tree → Option (Bool × Driver.Status)
  | .node op [.node "ImplicitCastExpr IntegralCast:unsigned int" [
      .node "ImplicitCastExpr LValueToRValue:Outcome" [.node "DeclRefExpr VarDecl outcome:Outcome" []]],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [value]] => do
    let tag ← outcome value
    match op with
    | "BinaryOperator ==:int" => return (true,tag)
    | "BinaryOperator !=:int" => return (false,tag)
    | _ => none
  | _ => none

def decodeDriver : Tree → Option Loop
  | .node "FunctionDecl static walk:Outcome (Machine *, RsSpan, _Bool, Layout *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl program:RsSpan" [],
      .node "ParmVarDecl scan:_Bool" [],.node "ParmVarDecl layout:Layout *" [],
      .node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl s:WalkState" []],start,
        .node "DeclStmt" [.node "VarDecl outcome:Outcome" []],
        .node "DoStmt" [.node "CompoundStmt" [.node "BinaryOperator =:Outcome"
          [.node "DeclRefExpr VarDecl outcome:Outcome" [],step]],test],
        .node "ReturnStmt" [ret]]] => do
    guard (startCall program start && stepCall program scanArg layoutArg step)
    let (equal,tag) ← condition test
    return ⟨equal,tag,← returning ret⟩
  | _ => none

theorem start_decoded : (decodeStart importedStartWalk).isSome = true := by rfl
theorem driver_decoded : (decodeDriver importedWalk).isSome = true := by rfl

def initial := (decodeStart importedStartWalk).get start_decoded
def driver := (decodeDriver importedWalk).get driver_decoded

theorem initial_eq : initial = Driver.startBody := by rfl
theorem driver_eq : driver = Driver.driver := by rfl

theorem round_trip :
    decodeStart (RestrictedC.Verifier.Walk.startWalk.tree false) = some initial ∧
    decodeDriver (RestrictedC.Verifier.Walk.walk.tree false) = some driver := by
  rw [← RestrictedC.Verifier.Walk.start_walk_source, ← RestrictedC.Verifier.Walk.walk_source]
  exact ⟨(Option.some_get start_decoded).symm,(Option.some_get driver_decoded).symm⟩

end RegScript.CSource.Walk

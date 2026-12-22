import RegScript.CSource.Walk.Tests

namespace RegScript.CSource.Walk
open DirectoryLoop (machine)

private def headerCall : Tree → Bool
  | .node "CallExpr:Outcome" [
      .node "ImplicitCastExpr FunctionToPointerDecay:Outcome (*)(Machine *, _Bool, WalkState *)"
        [.node "DeclRefExpr FunctionDecl walk_header:Outcome (Machine *, _Bool, WalkState *)" []],
      m,flag,s] =>
    machine m && scanArg flag && stateArg s
  | _ => false

private def headerResult : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "ImplicitCastExpr LValueToRValue:Outcome"
      [.node "DeclRefExpr VarDecl outcome:Outcome" []]] => true
  | _ => false

private def returning : Tree → Option Step.Action
  | .node "ConditionalOperator:unsigned int" [
      .node "BinaryOperator ==:int" [x,.node "ImplicitCastExpr IntegralCast:unsigned int" [test]],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [yes],no] => do
    guard (headerResult x && headerResult no)
    let .complete ← outcome test | none
    let .more ← outcome yes | none
    return .returnHeader
  | x => match outcome x with
    | some .complete => some .complete
    | some .more => some .more
    | _ => none

private def declare : Tree → Option Step.Action
  | .node "VarDecl r:Reader *" [.node "UnaryOperator &:Reader *" [.node "MemberExpr ->reader:Reader" [s]]] => do
    guard (stateArg s)
    return .reader
  | .node "VarDecl outcome:Outcome" [call] => do
    guard (headerCall call)
    return .header
  | .node "VarDecl f:Frame *" [.node "UnaryOperator &:Frame *" [.node "ArraySubscriptExpr:Frame" [
      .node "ImplicitCastExpr ArrayToPointerDecay:Frame *" [.node "MemberExpr ->frames:Frame[36]" [s]],idx]]] => do
    guard (stateArg s && top "depth" idx)
    return .frame
  | _ => none

private def storeSize (dst src : Tree) : Option Step.Action :=
  if position dst && frameWord "resume" src then some .pos
  else if limit dst && frameWord "parent_end" src then some .limit
  else if limit dst && frameWord "resume" src then some .falseLimit
  else none

def stepAction : Tree → Option Step.Action
  | .node "DeclStmt" [x] => declare x
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralCast:Outcome" [x]] => returning x
  | .node "UnaryOperator --:unsigned int" [.node name [s]] => do
    guard (stateArg s)
    match name with
    | "MemberExpr ->depth:unsigned int" => return .decDepth
    | "MemberExpr ->loops:unsigned int" => return .decLoops
    | _ => none
  | .node "BinaryOperator =:size_t" [dst,.node "ImplicitCastExpr IntegralCast:size_t" [src]] =>
    storeSize dst src
  | .node "BinaryOperator =:_Bool" [.node "MemberExpr ->in_loop:_Bool" [m],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator !=:int" [x,
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "IntegerLiteral 0:int" []]]]] => do
    guard (machine m && counter "loops" x)
    return .inLoop
  | .node "BinaryOperator =:uint8_t" [.node "MemberExpr ->ordinal:uint8_t" [m],
      .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "MemberExpr ->outer_ordinal:uint8_t" [f]]] => do
    guard (machine m && frameArg f)
    return .outer
  | _ => none

end RegScript.CSource.Walk

import RegScript.CSource.Directory.Loop

namespace RegScript.CSource.DequeControl

set_option maxRecDepth 8192

private def initialReader : Tree → Option Nat
  | .node "DeclStmt" [.node "VarDecl reader:Reader" [.node "InitListExpr:Reader" [
      .node "ImplicitCastExpr LValueToRValue:RsSpan" [.node "DeclRefExpr ParmVarDecl program:RsSpan" []],
      .node "ImplicitCastExpr IntegralCast:size_t" [pos]]]] =>
    match pos with
    | .node "IntegerLiteral 0:int" [] => some 0
    | .node "IntegerLiteral 1:int" [] => some 1
    | _ => none
  | _ => none

private def emptyDirectory : Tree → Bool
  | .node "DeclStmt" [.node "VarDecl d:Deques" [.node "InitListExpr:Deques" [
      .node "InitListExpr:DequeBank[64]" [.node "ArrayFiller" [.node "ImplicitValueInitExpr:DequeBank" [],
        .node "InitListExpr:DequeBank" [
          .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "IntegerLiteral 0:int" []],
          .node "ImplicitValueInitExpr:uint32_t" [],.node "ImplicitValueInitExpr:uint32_t" [],
          .node "ImplicitValueInitExpr:uint32_t" [],.node "ImplicitValueInitExpr:unsigned int" [],
          .node "ImplicitValueInitExpr:unsigned int" []]]],
      .node "ImplicitValueInitExpr:_Bool" [],.node "ImplicitValueInitExpr:unsigned int" [],
      .node "ImplicitValueInitExpr:unsigned int" [],.node "ImplicitValueInitExpr:unsigned int" [],
      .node "ImplicitValueInitExpr:unsigned int" [],.node "ImplicitValueInitExpr:uint8_t *" [],
      .node "ImplicitValueInitExpr:const DequeRoutine *" [],.node "ImplicitValueInitExpr:uint8_t *" []]]] => true
  | _ => false

private def localReader : Tree → Bool
  | .node "UnaryOperator &:Reader *" [.node "DeclRefExpr VarDecl reader:Reader" []] => true
  | _ => false

private def layoutCall : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, unsigned int *)"
        [.node "DeclRefExpr FunctionDecl deque_layout:_Bool (Machine *, Reader *, unsigned int *)" []],m,r,
      .node "UnaryOperator &:unsigned int *" [.node "MemberExpr .bank_bytes:unsigned int"
        [.node "DeclRefExpr VarDecl d:Deques" []]]]] => DirectoryLoop.machine m && localReader r
  | _ => false

private def definitionsCall : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, DequeRoutine *)"
        [.node "DeclRefExpr FunctionDecl deque_definitions:_Bool (Machine *, Reader *, DequeRoutine *)" []],m,r,
      .node "ImplicitCastExpr ArrayToPointerDecay:DequeRoutine *"
        [.node "DeclRefExpr VarDecl defs:DequeRoutine[255]" []]]] => DirectoryLoop.machine m && localReader r
  | _ => false

private def takeRemaining : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],r,
      .node "BinaryOperator -:size_t" [.node "ImplicitCastExpr LValueToRValue:size_t"
        [.node "MemberExpr .len:size_t" [.node "DeclRefExpr ParmVarDecl program:RsSpan" []]],
        .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .pos:size_t"
          [.node "DeclRefExpr VarDecl reader:Reader" []]]],
      .node "UnaryOperator &:RsSpan *" [.node "DeclRefExpr VarDecl main:RsSpan" []]]] => localReader r
  | _ => false

/-- The three calls must share a reader. The final take supplies all
unread bytes to main and runs only if both earlier calls succeeded. -/
def decodeStart : List Tree → Option (Nat × List Tree)
  | r :: d :: .node "DeclStmt" [.node "VarDecl defs:DequeRoutine[255]" []] ::
    .node "BinaryOperator =:Deques *" [.node "MemberExpr ->deques:Deques *" [m],
      .node "UnaryOperator &:Deques *" [.node "DeclRefExpr VarDecl d:Deques" []]] ::
    .node "DeclStmt" [.node "VarDecl main:RsSpan" []] :: check :: rest => do
    guard (emptyDirectory d && DirectoryLoop.machine m)
    let .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [layout,defs],take] ←
      DirectoryLoop.reject check | none
    guard (layoutCall layout && definitionsCall defs && takeRemaining take)
    return (← initialReader r,rest)
  | _ => none

end RegScript.CSource.DequeControl

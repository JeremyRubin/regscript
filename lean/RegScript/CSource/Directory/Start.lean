import RegScript.CSource.Clang.Equality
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
      .node "ImplicitValueInitExpr:unsigned int" [],.node "ImplicitValueInitExpr:uint16_t *" [],
      .node "ImplicitValueInitExpr:uint32_t *" [],
      .node "ImplicitValueInitExpr:const DequeRoutine *" [],.node "ImplicitValueInitExpr:uint8_t *" [],
      .node "ImplicitValueInitExpr:uint8_t[255]" [],.node "ImplicitValueInitExpr:unsigned int" [],
      .node "ImplicitValueInitExpr:ReturnFrame *" [],.node "ImplicitValueInitExpr:RegisterShadow *" [],
      .node "ImplicitValueInitExpr:uint16_t" [],.node "ImplicitValueInitExpr:uint16_t" []]]] => true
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

private def definitions : Tree := .node "ImplicitCastExpr ArrayToPointerDecay:DequeRoutine *"
  [.node "DeclRefExpr VarDecl defs:DequeRoutine[255]" []]

private def routineCount : Tree := .node "ImplicitCastExpr LValueToRValue:unsigned int"
  [.node "MemberExpr .routine_count:unsigned int" [.node "DeclRefExpr VarDecl d:Deques" []]]

private def definitionsCall : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, DequeRoutine *, unsigned int)"
        [.node "DeclRefExpr FunctionDecl rs_directory_ranges:_Bool (Reader *, DequeRoutine *, unsigned int)" []],
      r,defs,count]] => localReader r && defs.same definitions && count.same routineCount
  | _ => false

private def installed : Tree → Bool
  | .node "BinaryOperator =:const DequeRoutine *" [
      .node "MemberExpr .routines:const DequeRoutine *" [.node "DeclRefExpr VarDecl d:Deques" []],
      .node "ImplicitCastExpr NoOp:const DequeRoutine *" [defs]] => defs.same definitions
  | _ => false

private def index : Tree := .node "ImplicitCastExpr LValueToRValue:unsigned int"
  [.node "DeclRefExpr VarDecl i:unsigned int" []]

private def descriptor (i : Tree) : Tree := .node "ArraySubscriptExpr:DequeRoutine" [definitions,i]

private def data (i : Tree) : Tree := .node "ImplicitCastExpr LValueToRValue:const uint8_t *"
  [.node "MemberExpr .data:const uint8_t *" [.node "MemberExpr .body:RsSpan" [descriptor i]]]

private def copyDepth (name : String) (prev : Tree) : Tree → Bool
  | .node "BinaryOperator =:unsigned int" [.node field [dst],
      .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node source [src]]] =>
    field == "MemberExpr ." ++ name ++ ":unsigned int" && source == field &&
      dst.same (descriptor index) && src.same (descriptor prev)
  | _ => false

/-- An alias inherits only the local depth maxima. It retains its own signature. -/
private def inheritSpan : Tree → Bool
  | .node "IfStmt" [.node "BinaryOperator &&:int" [i,.node "BinaryOperator ==:int" [a,b]],
      .node "CompoundStmt" [loops,branches,.node "ContinueStmt" []]] =>
    let prev := Tree.node "BinaryOperator -:unsigned int" [index,
      .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "IntegerLiteral 1:int" []]]
    i.same index && a.same (data index) && b.same (data prev) &&
      copyDepth "repeats" prev loops && copyDepth "conditionals" prev branches
  | _ => false

def routineTests : Tree → Option (Tree × Tree)
  | .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:unsigned int" [
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "IntegerLiteral 0:int" []]]],
      .node "Empty" [],.node "BinaryOperator <:int" [i,count],
      .node "UnaryOperator ++:unsigned int" [.node "DeclRefExpr VarDecl i:unsigned int" []],
      .node "CompoundStmt" [reuse,.node "DeclStmt" [.node "VarDecl routine:Outcome" [
        .node "CallExpr:Outcome" [
          .node "ImplicitCastExpr FunctionToPointerDecay:Outcome (*)(Machine *, DequeRoutine *)"
            [.node "DeclRefExpr FunctionDecl scan_deque_routine:Outcome (Machine *, DequeRoutine *)" []],
          m,.node "UnaryOperator &:DequeRoutine *" [row]]]],
        .node "IfStmt" [stop,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [early]]]]] => do
    guard (i.same index && count.same routineCount && inheritSpan reuse &&
      DirectoryLoop.machine m && row.same (descriptor index))
    return (stop,early)
  | _ => none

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
    .node "DeclStmt" [.node "VarDecl main:RsSpan" []] :: check :: install :: rest => do
    guard (installed install && emptyDirectory d && DirectoryLoop.machine m)
    let .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [layout,defs],take] ←
      DirectoryLoop.reject check | none
    guard (layoutCall layout && definitionsCall defs && takeRemaining take)
    return (← initialReader r,rest)
  | _ => none

end RegScript.CSource.DequeControl

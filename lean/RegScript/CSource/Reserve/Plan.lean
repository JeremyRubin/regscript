import RegScript.CSource.Reserve.Operands

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Step where
  badSize : Tree
  sentinel : Tree
  mark : Tree
  badProgram : Tree
  accumulating : Tree
  amount : Tree

structure Plan where
  badArgs : Tree
  total : Tree
  participating : Tree
  step : Step
  reset : Tree
  fallback : Tree
  overdraft : Tree
  debit : Tree
  ticks : Tree

private def reject : Tree → Option Tree
  | .node "IfStmt" [guard,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 0:int" []]]] => some guard
  | _ => none

private def header : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, RsDirectoryHeader *)"
        [.node "DeclRefExpr FunctionDecl rs_directory_header:_Bool (Reader *, RsDirectoryHeader *)" []],
      .node "UnaryOperator &:Reader *" [.node "DeclRefExpr VarDecl r:Reader" []],
      .node "UnaryOperator &:RsDirectoryHeader *" [.node "DeclRefExpr VarDecl header:RsDirectoryHeader" []]]] => true
  | _ => false

/-- Start at byte zero of the checked program and charge the contribution
from the same header that advanced the reader. -/
private def iteration : List Tree → Option Step
  | [.node "DeclStmt" [.node "VarDecl physical:size_t" [loadSize]], badSize,
     .node "DeclStmt" [.node "VarDecl contribution:uint32_t" [sentinel]],
     .node "IfStmt" [ptr,.node "CompoundStmt" [
       .node "BinaryOperator =:_Bool" [.node "DeclRefExpr VarDecl participating:_Bool" [],mark],
       .node "DeclStmt" [.node "VarDecl program:RsSpan" [.node "ImplicitCastExpr LValueToRValue:RsSpan"
         [.node "UnaryOperator *:const RsSpan" [loadProgram]]]],badProgram,
       .node "DeclStmt" [.node "VarDecl r:Reader" [.node "InitListExpr:Reader" [
         .node "ImplicitCastExpr LValueToRValue:RsSpan" [.node "DeclRefExpr VarDecl program:RsSpan" []],
         .node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 0:int" []]]]],
       .node "DeclStmt" [.node "VarDecl header:RsDirectoryHeader" []],call,
       .node "BinaryOperator =:uint32_t" [.node "DeclRefExpr VarDecl contribution:uint32_t" [],
         .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "MemberExpr .contribution:uint32_t"
           [.node "DeclRefExpr VarDecl header:RsDirectoryHeader" []]]]]],
     .node "IfStmt" [accumulating,
       .node "CompoundAssignOperator += [unsigned int,unsigned int]:uint32_t"
         [.node "DeclRefExpr VarDecl total:uint32_t" [],amount]]] => do
    guard (physicalLoad loadSize && programLoad ptr && programLoad loadProgram)
    guard (header (← reject call))
    return ⟨← reject badSize,sentinel,mark,← reject badProgram,accumulating,amount⟩
  | _ => none

private def loop : Tree → Option Step
  | .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:size_t" [.node "ImplicitCastExpr IntegralCast:size_t"
        [.node "IntegerLiteral 0:int" []]]],.node "Empty" [],
      .node "BinaryOperator <:int" [
        .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl i:size_t" []],
        .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr ParmVarDecl count:size_t" []]],
      .node "UnaryOperator ++:size_t" [.node "DeclRefExpr VarDecl i:size_t" []],
      .node "CompoundStmt" body] => iteration body
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl rs_reserve_transaction:_Bool (uint32_t *, const RsComputeInput *, size_t, uint32_t *)" [
      .node "ParmVarDecl block_remaining_cu:uint32_t *" [], .node "ParmVarDecl inputs:const RsComputeInput *" [],
      .node "ParmVarDecl count:size_t" [], .node "ParmVarDecl transaction_ticks:uint32_t *" [],
      .node "CompoundStmt" [badArgs,.node "DeclStmt" [.node "VarDecl total:uint32_t" [total]],
        .node "DeclStmt" [.node "VarDecl participating:_Bool" [participating]],forLoop,
        .node "IfStmt" [reset,.node "BinaryOperator =:uint32_t"
          [.node "DeclRefExpr VarDecl total:uint32_t" [],fallback]], overdraft,
        .node "CompoundAssignOperator -=:uint32_t" [.node "UnaryOperator *:uint32_t" [block],debit],
        .node "BinaryOperator =:uint32_t" [.node "UnaryOperator *:uint32_t"
          [.node "ImplicitCastExpr LValueToRValue:uint32_t *"
            [.node "DeclRefExpr ParmVarDecl transaction_ticks:uint32_t *" []]],ticks],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    guard (blockPtr block)
    return ⟨← reject badArgs,total,participating,← loop forLoop,reset,fallback,← reject overdraft,debit,ticks⟩
  | _ => none

theorem decoded : (decode source).isSome = true := by rfl

def plan := (decode source).get decoded

end RegScript.CSource.Reserve

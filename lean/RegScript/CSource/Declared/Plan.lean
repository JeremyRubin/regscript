import RegScript.CSource.Witness.Select
import RegScript.PooledEntry

namespace RegScript.CSource.Declared
open Witness.Check PooledEntry

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Recognize the machine's initial state in Clang field order.
The declared driver requires these defaults, including zero result,
empty stacks, the free-list sentinel, the program origin and length, an empty
digest cache and curve 1.
Keep the reader source as an expression for evaluation at the call. -/
private def machine : Tree → Option Tree
  | .node "DeclStmt" [.node "VarDecl m:Machine" [.node "InitListExpr:Machine" [
      .node "ImplicitCastExpr LValueToRValue:RsWorkspace *"
        [.node "DeclRefExpr ParmVarDecl w:RsWorkspace *" []],
      .node "ImplicitCastExpr LValueToRValue:const RsVerifier *"
        [.node "DeclRefExpr ParmVarDecl v:const RsVerifier *" []],
      .node "ImplicitValueInitExpr:RsResult" [],
      .node "InitListExpr:Reader" [stream,
        .node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 0:int" []]],
      .node "ImplicitValueInitExpr:uint16_t" [], .node "ImplicitValueInitExpr:uint16_t" [],
      .node "ImplicitValueInitExpr:uint16_t" [],
      .node "ImplicitCastExpr IntegralCast:uint16_t" [.node "IntegerLiteral 65535:int" []],
      .node "ImplicitValueInitExpr:uint8_t" [], .node "ImplicitValueInitExpr:_Bool" [],
      .node "ImplicitCastExpr LValueToRValue:const uint8_t *" [
        .node "MemberExpr .data:const uint8_t *" [.node "DeclRefExpr VarDecl program:RsSpan" []]],
      .node "ImplicitCastExpr LValueToRValue:size_t" [
        .node "MemberExpr .len:size_t" [.node "DeclRefExpr VarDecl program:RsSpan" []]],
      .node "ImplicitValueInitExpr:uint32_t" [], .node "ImplicitValueInitExpr:uint8_t" [],
      .node "ImplicitValueInitExpr:uint8_t[7][32]" [],
      .node "InitListExpr:RsCurve" [.node "IntegerLiteral 1:int" [],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "IntegerLiteral 66:int" []],
        .node "ImplicitValueInitExpr:RsSpan" []],
      .node "ImplicitValueInitExpr:Deques *" []]]] => some stream
  | _ => none

structure Funding where
  pooled : Tree
  balance : Tree
  block : Tree
  physical : Tree
  count : Tree

private def reserveCount : Tree → Option Tree
  | .node "IfStmt" [.node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(uint32_t *, const RsComputeInput *, size_t, uint32_t *)"
        [.node "DeclRefExpr FunctionDecl rs_reserve_transaction:_Bool (uint32_t *, const RsComputeInput *, size_t, uint32_t *)" []],
      .node "UnaryOperator &:uint32_t *" [.node "DeclRefExpr VarDecl block:uint32_t" []],
      .node "ImplicitCastExpr NoOp:const RsComputeInput *"
        [.node "UnaryOperator &:RsComputeInput *" [.node "DeclRefExpr VarDecl input:RsComputeInput" []]],
      count, .node "UnaryOperator &:uint32_t *" [.node "MemberExpr .remaining:uint32_t"
        [.node "MemberExpr .result:RsResult" [.node "DeclRefExpr VarDecl m:Machine" []]]]]],
      .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
        [.node "IntegerLiteral 0:int" []]]] => some count
  | _ => none

private def funding : Tree → Option Funding
  | .node "IfStmt" [pooled, .node "CompoundStmt" [.node "BinaryOperator =:uint32_t"
      [.node "MemberExpr .remaining:uint32_t" [.node "MemberExpr .result:RsResult"
        [.node "DeclRefExpr VarDecl m:Machine" []]], balance]],
      .node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl block:uint32_t" [block]],
        .node "DeclStmt" [.node "VarDecl input:RsComputeInput" [.node "InitListExpr:RsComputeInput"
          [physical,.node "ImplicitCastExpr NoOp:const RsSpan *"
            [.node "UnaryOperator &:RsSpan *" [.node "DeclRefExpr VarDecl program:RsSpan" []]]]]],
        call]] => do return ⟨pooled,balance,block,physical,← reserveCount call⟩
  | _ => none

structure Dispatch where
  bytes : Tree
  divisor : Tree
  program : Tree

private def dispatch : Tree → Option Dispatch
  | .node "BinaryOperator =:_Bool" [.node "DeclRefExpr VarDecl valid:_Bool" [],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator &&:int" [
        .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
          .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, size_t)"
            [.node "DeclRefExpr FunctionDecl debit:_Bool (Machine *, size_t)" []],
          .node "UnaryOperator &:Machine *" [.node "DeclRefExpr VarDecl m:Machine" []],
          .node "CallExpr:size_t" [
            .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, size_t)"
              [.node "DeclRefExpr FunctionDecl units:size_t (size_t, size_t)" []],bytes,divisor]]],
        .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
          .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, RsSpan)"
            [.node "DeclRefExpr FunctionDecl run_deque_program:_Bool (Machine *, RsSpan)" []],
          .node "UnaryOperator &:Machine *" [.node "DeclRefExpr VarDecl m:Machine" []],
          program]]]]] => some ⟨bytes,divisor,program⟩
  | _ => none

structure Driver where
  stream : Tree
  routines : Tree
  declared : Tree
  fund : Funding
  invoke : Dispatch
  epilogue : List Tree

/-- The legacy arm is left uninterpreted. Execution below requires
the actual branch test to select the declared arm. -/
def decode : List Tree → Option Driver
  | init :: .node "DeclStmt" [.node "VarDecl routines:_Bool" [routines]] ::
    .node "DeclStmt" [.node "VarDecl valid:_Bool" []] ::
    .node "IfStmt" [declared,.node "CompoundStmt" [fund,invoke],_] :: rest => do
    return ⟨← machine init,routines,declared,← funding fund,← dispatch invoke,rest⟩
  | _ => none

theorem decoded : (decode plan.rest).isSome = true := by rfl

def driver := (decode plan.rest).get decoded

end RegScript.CSource.Declared

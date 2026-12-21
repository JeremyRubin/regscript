import RegScript.CSourceDequeHeader

namespace RegScript.CSource.DequeHeader

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The output pointers and reader are disjoint. Recover each mask
and store independently from the checked C statements. -/
structure Plan where
  bankMask : Nat
  initial : Nat
  maxBanks : Nat
  flag : Nat
  maxCharge : Nat

private def constant : Tree → Option Nat
  | .node "IntegerLiteral 127:unsigned int" [] => some 127
  | .node "IntegerLiteral 128:unsigned int" [] => some 128
  | .node "IntegerLiteral 4294967295:unsigned int" [] => some 4294967295
  | .node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "DeclRefExpr EnumConstantDecl RS_DEQUE_BANKS:int" []] => some banks
  | .node "ImplicitCastExpr IntegralCast:uint32_t"
      [.node "DeclRefExpr EnumConstantDecl RS_BLOCK_COMPUTE_LIMIT:int" []] => some limit
  | _ => none

private def masked : Tree → Option Nat
  | .node "BinaryOperator &:unsigned int" [.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "ImplicitCastExpr LValueToRValue:uint8_t"
        [.node "DeclRefExpr VarDecl header:uint8_t" []]],mask] => constant mask
  | _ => none

private def reader : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Reader *" [.node "DeclRefExpr ParmVarDecl r:Reader *" []] => true
  | _ => false

private def counter : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int *"
      [.node "DeclRefExpr ParmVarDecl banks:unsigned int *" []] => true
  | _ => false

private def charge : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t *"
      [.node "DeclRefExpr ParmVarDecl contribution:uint32_t *" []] => true
  | _ => false

private def reject : Tree → Option Tree
  | .node "IfStmt" [guard,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 0:int" []]]] => some guard
  | _ => none

private def first : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint8_t *)"
        [.node "DeclRefExpr FunctionDecl rs_byte:_Bool (Reader *, uint8_t *)" []],r,
      .node "UnaryOperator &:uint8_t *" [.node "DeclRefExpr VarDecl header:uint8_t" []]]] => reader r
  | _ => false

private def bankLimit : Tree → Option Nat
  | .node "BinaryOperator >:int" [.node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node "UnaryOperator *:unsigned int" [b]],max] => do
    guard (counter b)
    constant max
  | _ => none

private def declared : Tree → Option (Nat × Nat)
  | .node "BinaryOperator &&:int" [bit,.node "BinaryOperator ||:int" [
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint32_t *)"
          [.node "DeclRefExpr FunctionDecl rs_uleb32:_Bool (Reader *, uint32_t *)" []],r,out]],
      .node "BinaryOperator >:int" [.node "ImplicitCastExpr LValueToRValue:uint32_t"
        [.node "UnaryOperator *:uint32_t" [value]],max]]] => do
    guard (reader r && charge out && charge value)
    return (← masked bit, ← constant max)
  | _ => none

private def nonempty : Tree → Bool
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "BinaryOperator <:int" [
        .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr ->pos:size_t" [r]],
        .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:size_t"
          [.node "MemberExpr ->bytes:RsSpan" [s]]]]]] => reader r && reader s
  | _ => false

def decode : Tree → Option Plan
  | .node "FunctionDecl static read_deque_header:_Bool (Reader *, unsigned int *, uint32_t *)" [
      .node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl banks:unsigned int *" [],
      .node "ParmVarDecl contribution:uint32_t *" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl header:uint8_t" []],load,
        .node "BinaryOperator =:unsigned int" [.node "UnaryOperator *:unsigned int" [b],mask],
        .node "BinaryOperator =:uint32_t" [.node "UnaryOperator *:uint32_t" [out],initial],
        check,read,finish]] => do
    guard (first (← reject load) && counter b && charge out && nonempty finish)
    let (bit,max) ← declared (← reject read)
    return ⟨← masked mask, ← constant initial, ← bankLimit (← reject check), bit, max⟩
  | _ => none

theorem decoded : (decode source).isSome = true := by rfl

def plan := (decode source).get decoded

end RegScript.CSource.DequeHeader

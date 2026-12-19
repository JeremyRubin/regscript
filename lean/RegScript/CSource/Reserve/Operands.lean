import RegScript.CSourceReserve

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A missing program denotes a non-participating input. A present
span with null data is rejected even when its length is zero. -/
structure Span where
  bytes : List UInt8
  backed : Bool := true

structure Record where
  physical : Nat
  program : Option Span

structure Args where
  block : Option UInt32
  ticks : Bool
  inputs : Bool
  count : Nat

structure Acc where
  total : Nat
  participating : Bool

structure Env where
  args : Args
  acc : Option Acc := none
  current : Option Record := none
  contribution : Option Nat := none

private def currentInput : Tree → Bool
  | .node "ArraySubscriptExpr:const RsComputeInput" [
      .node "ImplicitCastExpr LValueToRValue:const RsComputeInput *"
        [.node "DeclRefExpr ParmVarDecl inputs:const RsComputeInput *" []],
      .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl i:size_t" []]] => true
  | _ => false

def physicalLoad : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t"
      [.node "MemberExpr .physical_witness_bytes:const size_t" [a]] => currentInput a
  | _ => false

def programLoad : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:const RsSpan *"
      [.node "MemberExpr .program:const RsSpan *const" [a]] => currentInput a
  | _ => false

def blockPtr : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t *"
      [.node "DeclRefExpr ParmVarDecl block_remaining_cu:uint32_t *" []] => true
  | _ => false

private def span (e : Env) := e.current.bind Record.program

/-- Typed integer operands for the reservation loop and its guards.
Compute unsigned operations at the Clang result width. A failed
dereference, unavailable local or unsupported form has no value. -/
def number (e : Env) : Tree → Option Nat
  | .node "IntegerLiteral 0:int" [] => some 0
  | .node "IntegerLiteral 1:int" [] => some 1
  | .node "IntegerLiteral 16:int" [] => some 16
  | .node "IntegerLiteral 164:unsigned int" [] => some 164
  | .node "IntegerLiteral 4294967295:unsigned int" [] => some 4294967295
  | .node "DeclRefExpr EnumConstantDecl RS_MAX_WITNESS:int" [] => some maxWitness
  | .node "DeclRefExpr EnumConstantDecl RS_BLOCK_COMPUTE_LIMIT:int" [] => some blockLimit
  | .node "DeclRefExpr EnumConstantDecl RS_TICKS_PER_CU:int" [] => some ticksPerUnit
  | .node "ImplicitCastExpr LValueToRValue:size_t"
      [.node "DeclRefExpr ParmVarDecl count:size_t" []] => some e.args.count
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "UnaryOperator *:uint32_t" [p]] =>
    if blockPtr p then e.args.block.map UInt32.toNat else none
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl physical:size_t" []] =>
    e.current.map Record.physical
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:size_t"
      [.node "DeclRefExpr VarDecl program:RsSpan" []]] => (span e).map fun p => p.bytes.length
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl total:uint32_t" []] =>
    e.acc.map Acc.total
  | .node "ImplicitCastExpr LValueToRValue:uint32_t"
      [.node "DeclRefExpr VarDecl contribution:uint32_t" []] => e.contribution
  | .node "ImplicitCastExpr IntegralCast:size_t" [x] => number e x
  | .node "ImplicitCastExpr IntegralCast:uint32_t" [x]
  | .node "CStyleCastExpr IntegralCast:uint32_t" [x] => do return (← number e x) % 2^32
  | .node "BinaryOperator +:unsigned int" [x,y] =>
    do return ((← number e x) + (← number e y)) % 2^32
  | .node "BinaryOperator *:uint32_t" [x,y] =>
    do return ((← number e x) * (← number e y)) % 2^32
  | .node "BinaryOperator *:size_t" [x,y] =>
    do return ((← number e x) * (← number e y)) % 2^64
  | .node "ConditionalOperator:unsigned int" [.node "BinaryOperator ==:int" [a,b],x,y] => do
    if (← number e a) == (← number e b) then number e x else number e y
  | _ => none

def test (e : Env) : Tree → Option Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t *"
      [.node "DeclRefExpr ParmVarDecl block_remaining_cu:uint32_t *" []] => some e.args.block.isSome
  | .node "ImplicitCastExpr LValueToRValue:uint32_t *"
      [.node "DeclRefExpr ParmVarDecl transaction_ticks:uint32_t *" []] => some e.args.ticks
  | .node "ImplicitCastExpr LValueToRValue:const RsComputeInput *"
      [.node "DeclRefExpr ParmVarDecl inputs:const RsComputeInput *" []] => some e.args.inputs
  | .node "ImplicitCastExpr LValueToRValue:const uint8_t *" [.node "MemberExpr .data:const uint8_t *"
      [.node "DeclRefExpr VarDecl program:RsSpan" []]] => (span e).map Span.backed
  | .node "ImplicitCastExpr LValueToRValue:_Bool" [.node "DeclRefExpr VarDecl participating:_Bool" []] =>
    e.acc.map Acc.participating
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [x] => test e x
  | .node "UnaryOperator !:int" [x] => do return !(← test e x)
  | .node "BinaryOperator >:int" [x,y] => do return decide ((← number e x) > (← number e y))
  | .node "BinaryOperator <=:int" [x,y] => do return decide ((← number e x) ≤ (← number e y))
  | .node "BinaryOperator ||:int" [x,y] => do
    if ← test e x then some true else test e y
  | .node "BinaryOperator &&:int" [x,y] => do
    if ← test e x then test e y else some false
  | x => do return (← number e x) != 0

end RegScript.CSource.Reserve

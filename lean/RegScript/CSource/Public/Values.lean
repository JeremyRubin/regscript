import RegScript.CSourceTree
import RegScript.PooledEntry

/-! Executable fragment of the typed Clang trees used by the two
public verifier wrappers. The workspace, verifier and item spans are
backed. Pointers name disjoint objects. An absent output or balance
denotes a null argument. Unsupported operations and uninitialized
reads give no derivation, even if the wrapper is expected to reject. -/
namespace RegScript.CSource.Public
open PooledEntry

inductive Pointer where
  | workspace | verifier | authenticate | items | result | receipt | ticks | null
  deriving DecidableEq

inductive Value where
  | pointer (p : Pointer)
  | integer (n : Nat)
  | record (r : Receipt)

def Value.truth : Value → Option Bool
  | .pointer p => some (p != .null)
  | .integer n => some (n != 0)
  | .record _ => none

structure Parameters where
  count : Nat
  physical : Nat

structure Frame where
  balance : Option UInt32
  output : Option Receipt
  receipt : Option Receipt := none
  ok : Option Bool := none
  clearedError : Bool := false
  machine : Option Receipt := none
  valid : Option Bool := none
  finish : Option Bool := none

private def nullable (p : Pointer) (present : Bool) : Value :=
  .pointer (if present then p else .null)

private def load (params : Parameters) (s : Frame) : Tree → Option Value
  | .node "DeclRefExpr ParmVarDecl w:RsWorkspace *" [] => some (.pointer .workspace)
  | .node "DeclRefExpr ParmVarDecl v:const RsVerifier *" [] => some (.pointer .verifier)
  | .node "DeclRefExpr ParmVarDecl items:const RsSpan *" [] => some (.pointer .items)
  | .node "DeclRefExpr ParmVarDecl count:size_t" [] => some (.integer params.count)
  | .node "DeclRefExpr ParmVarDecl physical_program_bytes:size_t" [] => some (.integer params.physical)
  | .node "DeclRefExpr ParmVarDecl remaining_ticks:uint32_t *" [] => some (nullable .ticks s.balance.isSome)
  | .node "DeclRefExpr ParmVarDecl result:RsResult *" [] => some (nullable .result s.output.isSome)
  | .node "DeclRefExpr VarDecl valid:_Bool" [] => s.valid.map fun b => .integer b.toNat
  | .node "MemberExpr .result:RsResult" [.node "DeclRefExpr VarDecl m:Machine" []] =>
    s.machine.map .record
  | .node "DeclRefExpr VarDecl ok:_Bool" [] => s.ok.map fun b => .integer b.toNat
  | .node "DeclRefExpr VarDecl receipt:RsResult" [] => s.receipt.map .record
  | .node "MemberExpr .remaining:uint32_t" [.node "DeclRefExpr VarDecl receipt:RsResult" []] =>
    s.receipt.map fun r => .integer r.remaining.toNat
  | _ => none

private def word : Value → Option UInt32
  | .integer n => some n.toUInt32
  | _ => none

/-- Clang expands omitted members to ImplicitValueInitExpr. Account for
all five fields, including a nonzero initializer if one is introduced. -/
private def record : List Value → Option Value
  | [a,b,c,d,e] => do
    return .record ⟨← word a, ← word b, ← word c, ← word d, ← word e⟩
  | _ => none

mutual

/-- Operands for the receipt observation. The finalizer is a host
reply. Its workspace effects are outside this observation.
The conditional and logical operators
evaluate only the selected arms. The enclosing tree equality checks
the exact types of all loads and implicit conversions. -/
def eval (params : Parameters) (s : Frame) : Tree → Option Value
  | .node "IntegerLiteral 0:int" [] | .node "ImplicitValueInitExpr:uint32_t" [] =>
    some (.integer 0)
  | .node "IntegerLiteral 1:int" [] => some (.integer 1)
  | .node "IntegerLiteral 3:int" [] => some (.integer 3)
  | .node "IntegerLiteral 4:int" [] => some (.integer 4)
  | .node "ImplicitCastExpr LValueToRValue:_Bool (*)(void *, RsSpan, RsSpan, RsSpan)"
      [.node "MemberExpr ->authenticate:_Bool (*const)(void *, RsSpan, RsSpan, RsSpan)" [p]] =>
    match eval params s p with
    | some (.pointer .verifier) => some (.pointer .authenticate)
    | _ => none
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(RsWorkspace *)"
        [.node "DeclRefExpr FunctionDecl rs_workspace_finish:_Bool (RsWorkspace *)" []],p] =>
    match eval params s p with
    | some (.pointer .workspace) => s.finish.map fun b => .integer b.toNat
    | _ => none
  | .node "CStyleCastExpr NullToPointer:void *" [.node "IntegerLiteral 0:int" []] =>
    some (.pointer .null)
  | .node "UnaryOperator &:RsResult *" [.node "DeclRefExpr VarDecl receipt:RsResult" []] =>
    some (.pointer .receipt)
  | .node "ImplicitCastExpr LValueToRValue:RsResult"
      [.node "CompoundLiteralExpr:RsResult" [.node "InitListExpr:RsResult" fields]] =>
    (operands params s fields).bind record
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [x] => do
    return .integer (← (← eval params s x).truth).toNat
  | .node "ImplicitCastExpr IntegralCast:int" [x]
  | .node "ImplicitCastExpr IntegralCast:size_t" [x]
  | .node "ImplicitCastExpr IntegralCast:uint32_t" [x]
  | .node "ImplicitCastExpr NoOp:const uint32_t *" [x]
  | .node "ImplicitCastExpr NullToPointer:const uint32_t *" [x] => eval params s x
  | .node "UnaryOperator !:int" [x] => do
    return .integer (!(← (← eval params s x).truth)).toNat
  | .node "BinaryOperator !=:int" [x,y] => do
    let .integer a ← eval params s x | none
    let .integer b ← eval params s y | none
    return .integer (a != b).toNat
  | .node "BinaryOperator ||:int" [x,y] => do
    if ← (← eval params s x).truth then return .integer 1
    return .integer (← (← eval params s y).truth).toNat
  | .node "BinaryOperator &&:int" [x,y] => do
    if ← (← eval params s x).truth then
      return .integer (← (← eval params s y).truth).toNat
    return .integer 0
  | .node "ConditionalOperator:uint32_t" [test,x,y] => do
    if ← (← eval params s test).truth then eval params s x else eval params s y
  | .node "ImplicitCastExpr LValueToRValue:RsWorkspace *" [x]
  | .node "ImplicitCastExpr LValueToRValue:const RsVerifier *" [x]
  | .node "ImplicitCastExpr LValueToRValue:const RsSpan *" [x]
  | .node "ImplicitCastExpr LValueToRValue:size_t" [x]
  | .node "ImplicitCastExpr LValueToRValue:uint32_t *" [x]
  | .node "ImplicitCastExpr LValueToRValue:RsResult *" [x]
  | .node "ImplicitCastExpr LValueToRValue:RsResult" [x]
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [x]
  | .node "ImplicitCastExpr LValueToRValue:_Bool" [x] => load params s x
  | _ => none

def operands (params : Parameters) (s : Frame) : List Tree → Option (List Value)
  | [] => some []
  | x :: xs => do return (← eval params s x) :: (← operands params s xs)

end

def assign (s : Frame) : Pointer → Value → Option Frame
  | .ticks, .integer n => if s.balance.isSome then some {s with balance := some n.toUInt32} else none
  | .result, .record r => if s.output.isSome then some {s with output := some r} else none
  | .receipt, .record r => some {s with receipt := some r}
  | _, _ => none

end RegScript.CSource.Public

import RegScript.CSource.Value.Calls
import RegScript.ValueSource

namespace RegScript.CSource.ValueJoin
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

structure Rules where
  high : Nat
  low : Nat
  limit : Nat
  full : Nat
  empty : UInt64

private def inputs : Tree → Option (Nat × Nat × Nat)
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
        .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [a,b],hi],lo],s],w],
      .node "BinaryOperator >:int" [x,n]] => do
    guard (operand "high" a && operand "low" b && readByte "shift" s && readByte "width" w &&
      promoted "shift" x)
    return (← longer "high" hi,← longer "low" lo,← number n)
  | _ => none

private def read (name : String) : Tree → Bool
  | .node "CallExpr:uint64_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:uint64_t (*)(RsSpan)"
        [.node "DeclRefExpr FunctionDecl read_uint:uint64_t (RsSpan)" []],v] =>
    loaded name "RsSpan" v
  | _ => false

private def edge : Tree → Option (Nat × UInt64)
  | .node "IfStmt" [.node "BinaryOperator ==:int" [s,n],
      .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
        .node "BinaryOperator &&:int" [.node "BinaryOperator ==:int" [
          a,.node "ImplicitCastExpr IntegralCast:uint64_t" [zero]],
          .node "ImplicitCastExpr IntegralCast:int" [call]]]]] => do
    guard (promoted "shift" s && loaded "a" "uint64_t" a &&
      loaded "b" "uint64_t" (← writeWord call))
    return (← number n,(← number zero).toUInt64)
  | _ => none

/-- The type of the UINT64_MAX operand and the shift result must agree. -/
private def maximum : Tree → Bool
  | .node "BinaryOperator >>:unsigned long long" [
      .node "IntegerLiteral 18446744073709551615:unsigned long long" [],s]
  | .node "BinaryOperator >>:unsigned long" [
      .node "IntegerLiteral 18446744073709551615:unsigned long" [],s] => promoted "shift" s
  | _ => false

private def overflow : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator >>:uint64_t" [b,s],
      .node "BinaryOperator >:int" [a,maxWord]] =>
    loaded "b" "uint64_t" b && promoted "shift" s && loaded "a" "uint64_t" a && maximum maxWord
  | _ => false

private def pack : Tree → Bool
  | .node "BinaryOperator |:uint64_t" [.node "BinaryOperator <<:uint64_t" [a,s],b] =>
    loaded "a" "uint64_t" a && promoted "shift" s && loaded "b" "uint64_t" b
  | _ => false

def decode (tree : Tree) : Option Rules := do
  let [.node "DeclStmt" [.node "VarDecl high:RsSpan" [],.node "VarDecl low:RsSpan" []],
       .node "DeclStmt" [.node "VarDecl shift:uint8_t" [],.node "VarDecl width:uint8_t" []],
       check,.node "DeclStmt" [.node "VarDecl a:uint64_t" [a],.node "VarDecl b:uint64_t" [b]],
       full,over,.node "ReturnStmt" [write]] ← handler "join_bits" tree | none
  let (hi,lo,limit) ← inputs (← DirectoryLoop.reject check)
  let (bits,empty) ← edge full
  guard (read "high" a && read "low" b && overflow (← DirectoryLoop.reject over) &&
    pack (← writeWord write))
  return ⟨hi,lo,limit,bits,empty⟩

theorem decoded : (decode Value.importedJoinBits).isSome = true := by rfl
def rules := (decode Value.importedJoinBits).get decoded

theorem fields : rules = ⟨8,8,64,64,0⟩ := by rfl

theorem round_trip (abi : WordABI) : decode (Value.joinBits.tree false abi) = some rules := by
  cases abi <;> rfl

/-- C never shifts by the word width. In particular, the edge check
cannot be folded into a modulo-64 shift by the Lean evaluator. -/
theorem shift_safe (s : UInt8) (small : s.toNat ≤ rules.limit)
    (ordinary : s.toNat ≠ rules.full) : s.toNat < 64 := by
  rw [fields] at small ordinary
  change s.toNat ≤ 64 at small
  change s.toNat ≠ 64 at ordinary
  omega

end RegScript.CSource.ValueJoin

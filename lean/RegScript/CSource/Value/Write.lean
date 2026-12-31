import RegScript.CSource.Value.Inverse
import RegScript.CSource.Value.Serialize
import RegScript.Verifier.Source.Value
import RegScript.Verifier.Source.Hash

namespace RegScript.CSource.WordWrite
open ValueOperand RestrictedC.Verifier

/-- Both loops store the low byte before shifting the unsigned value. -/
private def step (buffer index : Tree → Bool) : Tree → Option (Fin 64)
  | .node "CompoundStmt" [
      .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [ptr,i],
        .node "CStyleCastExpr IntegralCast:uint8_t" [v]],
      .node "CompoundAssignOperator >>=:uint64_t" [target,n]] => do
    let value := param "value" "uint64_t"
    guard (buffer ptr && index i && load "uint64_t" value v && value target)
    readShift n
  | _ => none

private def extractAddress : Tree → Option (Fin 64)
  | .node "FunctionDecl static put_be:void (uint8_t *, size_t, uint64_t)" [
      .node "ParmVarDecl bytes:uint8_t *" [],.node "ParmVarDecl width:size_t" [],
      .node "ParmVarDecl value:uint64_t" [],.node "CompoundStmt" [
        .node "WhileStmt" [width,body]]] => do
    guard (load "size_t" (param "width" "size_t") width)
    step (load "uint8_t *" (param "bytes" "uint8_t *"))
      (fun | .node "UnaryOperator --:size_t" [w] => param "width" "size_t" w | _ => false) body
  | _ => none

def address := decodeHandler extractAddress Hash.putBeHandler

theorem address_iff (tree : Tree) (shift : Fin 64)
    (literal : readLiteral shift.val = some shift.val) :
    address tree = some shift ↔ tree = (Hash.putBeHandler shift).tree false := by
  apply decodeHandler.exact_iff
  simp only [Hash.putBeHandler,Program.tree,
    show ("void".toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change readShift ((Expr.num shift.val i).tree .ullong) = _
  exact readShift_tree shift literal

private def width := load "unsigned int" (param "width" "unsigned int")

private def bounds : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [x],
      .node "BinaryOperator >:int" [.node "ImplicitCastExpr IntegralCast:unsigned long" [y],
        .node "UnaryExprOrTypeTraitExpr sizeof:unsigned long" [out]]] =>
    width x && width y && variableRef "out" "uint8_t[8]" out
  | _ => false

private def previous : Tree → Bool
  | .node "BinaryOperator -:unsigned int" [i,.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "IntegerLiteral 1:int" []]] => loaded "i" "unsigned int" i
  | _ => false

private def slot : Tree → Bool
  | .node "ConditionalOperator:unsigned int" [
      .node "ImplicitCastExpr IntegralCast:int" [order],
      .node "BinaryOperator -:unsigned int" [w,i],prev] =>
    load "_Bool" (param "little" "_Bool") order && width w &&
      loaded "i" "unsigned int" i && previous prev
  | _ => false

private def reverseLoop : Tree → Option (Fin 64)
  | .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:unsigned int" [w]],.node "Empty" [],
      .node "BinaryOperator >:int" [i,.node "ImplicitCastExpr IntegralCast:unsigned int"
        [.node "IntegerLiteral 0:int" []]],
      .node "UnaryOperator --:unsigned int" [.node "DeclRefExpr VarDecl i:unsigned int" []],body] => do
    guard (width w && loaded "i" "unsigned int" i)
    step (array "out" 8) slot body
  | _ => none

private def finish : Tree → Option UInt64
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
      .node "BinaryOperator &&:int" [.node "BinaryOperator ==:int" [
        v,.node "ImplicitCastExpr IntegralCast:uint64_t" [n]],.node "ImplicitCastExpr IntegralCast:int"
          [write]]]] => do
    let .node "ImplicitCastExpr IntegralCast:size_t" [w] ← writeSpan (array "out" 8) write | none
    guard (load "uint64_t" (param "value" "uint64_t") v && width w)
    return (← number n).toUInt64
  | _ => none

private def extract : Tree → Option Value.WriteSpec
  | .node "FunctionDecl static write_uint:_Bool (Machine *, unsigned int, uint64_t, unsigned int, _Bool)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl dst:unsigned int" [],
      .node "ParmVarDecl value:uint64_t" [],.node "ParmVarDecl width:unsigned int" [],
      .node "ParmVarDecl little:_Bool" [],
      .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl out:uint8_t[8]" []],check,loop,ret]] => do
    guard (bounds (← DirectoryLoop.reject check))
    return ⟨← reverseLoop loop,← finish ret⟩
  | _ => none

def checked := decodeHandler extract Value.WriteSpec.handler

theorem decode_iff (tree : Tree) (spec : Value.WriteSpec)
    (shift : readLiteral spec.shift.val = some spec.shift.val)
    (remainder : readLiteral spec.remainder.toNat = some spec.remainder.toNat) :
    checked tree = some spec ↔ tree = spec.handler.tree false := by
  apply decodeHandler.exact_iff
  simp only [Value.WriteSpec.handler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    return (⟨← readShift ((Expr.num spec.shift.val i).tree .ullong),
      ← (do return (← readLiteral spec.remainder.toNat).toUInt64)⟩ : Value.WriteSpec)) = _
  simp only [remainder,readShift_tree spec.shift shift,bind,pure,Option.bind_some,
    Nat.toUInt64,UInt64.ofNat_toNat]

theorem address_ok : (address Hash.importedPutBe).isSome = true := by rfl

theorem checked_ok : (checked Value.importedWriteUint).isSome = true := by
  rw [Value.write_uint_source]
  rfl

def addressShift := (address Hash.importedPutBe).get address_ok
theorem address_emitted : Hash.putBeHandler addressShift = Hash.putBe := by rfl

def writer := (checked Value.importedWriteUint).get checked_ok

theorem emitted : writer.handler = Value.writeUint := by rfl

theorem round_trip : address (Hash.putBe.tree false) = some addressShift ∧
    checked (Value.writeUint.tree false) = some writer := by
  rw [← Hash.put_be_source, ← Value.write_uint_source]
  exact ⟨(Option.some_get address_ok).symm,(Option.some_get checked_ok).symm⟩

theorem byte_step : addressShift.val.toUInt64 = 8 := by rfl
theorem shared : writer = ⟨addressShift,0⟩ := by rfl

def _root_.RegScript.RestrictedC.Verifier.Value.WriteSpec.run (p : Value.WriteSpec) (little : Bool)
    (v : UInt64) (width : UInt8) : Option Bytes := do
  guard (1 ≤ width.toNat ∧ width.toNat ≤ 8)
  let (rest, bytes) := BaseValue.uintLoop p.shift.val.toUInt64 width.toNat v
  guard (rest = p.remainder)
  return if little then bytes.reverse else bytes

/-- No write occurs for an invalid width or a nonzero high part. -/
theorem run_eq (little : Bool) (v : UInt64) (w : UInt8) :
    writer.run little v w =
      if 1 ≤ w.toNat ∧ w.toNat ≤ 8 ∧ v.toNat < 256^w.toNat
      then some (if little then (VM.bigEndian v.toNat w.toNat).reverse
                 else VM.bigEndian v.toNat w.toNat) else none := by
  have loop := BaseValue.uintLoop_eq w.toNat v
  have zero : (BaseValue.uintLoop 8 w.toNat v).1 = 0 ↔ v.toNat < 256^w.toNat := by
    rw [← UInt64.toNat_inj, loop.1, UInt64.toNat_zero, Nat.div_eq_zero_iff]
    simp
  by_cases a : 1 ≤ w.toNat <;> by_cases b : w.toNat ≤ 8 <;> by_cases c : v.toNat < 256^w.toNat <;>
    simp [Value.WriteSpec.run, shared, byte_step, guard, zero, loop.2, a, b, c, failure]

end RegScript.CSource.WordWrite

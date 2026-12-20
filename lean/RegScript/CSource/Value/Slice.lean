import RegScript.CSource.Value.Calls
import RegScript.ValueSource

namespace RegScript.CSource.ValueSlice
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def offset := loaded "offset" "size_t"
private def padding := loaded "padding" "size_t"
private def bits := loaded "bits" "size_t"
private def byteMode := loaded "byte_mode" "_Bool"
private def span := variableRef "value" "RsSpan"

private def flagMask : Tree → Option Nat
  | .node "BinaryOperator &:int" [x,n] => do
    guard (promoted "flags" x)
    number n
  | _ => none

private def input : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
        .node "BinaryOperator ||:int" [f,src],start],len],w],.node "UnaryOperator !:int" [out]] => do
    let .node "ImplicitCastExpr IntegralCast:uint8_t" [sel] ← source "value" src | none
    guard (readByte "flags" f && readByte "start" start && readByte "length" len &&
      readByte "width" w && loaded "width" "uint8_t" out)
    flagMask sel
  | _ => none

private def adjust : Tree → Option Nat
  | .node "IfStmt" [test,.node "CompoundStmt" [check,
      .node "CompoundAssignOperator +=:size_t" [dst,.node "ImplicitCastExpr IntegralCast:size_t" [
        .node "BinaryOperator *:unsigned int" [
          .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "ImplicitCastExpr LValueToRValue:uint8_t"
            [.node "MemberExpr ->ordinal:uint8_t" [m]]],
          .node "CStyleCastExpr IntegralCast:unsigned int" [len]]]]]] => do
    let .node "UnaryOperator !:int" [.node "ImplicitCastExpr LValueToRValue:_Bool"
      [.node "MemberExpr ->in_loop:_Bool" [state]]] ← DirectoryLoop.reject check | none
    guard (DirectoryLoop.machine m && DirectoryLoop.machine state && variableRef "offset" "size_t" dst &&
      loaded "length" "uint8_t" len)
    flagMask test
  | _ => none

private def mode : Tree → Option Nat
  | .node "DeclStmt" [.node "VarDecl byte_mode:_Bool" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
      .node "BinaryOperator !=:int" [test,.node "IntegerLiteral 0:int" []]]]] => flagMask test
  | _ => none

private def bitCount : Tree → Bool
  | .node "DeclStmt" [.node "VarDecl bits:size_t" [.node "ImplicitCastExpr IntegralCast:size_t" [
      .node "ConditionalOperator:unsigned int" [.node "ImplicitCastExpr IntegralCast:int" [mode],
        .node "BinaryOperator *:unsigned int" [.node "IntegerLiteral 8:unsigned int" [],a],b]]]] =>
    byteMode mode && widened "length" a && widened "length" b
  | _ => false

private def scale : Tree → Bool
  | .node "IfStmt" [test,.node "CompoundAssignOperator *=:size_t" [dst,
      .node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 8:int" []]]] =>
    byteMode test && variableRef "offset" "size_t" dst
  | _ => false

private def charge : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator >:int" [.node "BinaryOperator +:size_t" [off,n],
        .node "BinaryOperator *:size_t" [.node "ImplicitCastExpr IntegralCast:size_t"
          [.node "IntegerLiteral 8:int" []],len]],
      .node "BinaryOperator >:int" [m,.node "ImplicitCastExpr IntegralCast:size_t" [
        .node "BinaryOperator *:unsigned int" [.node "IntegerLiteral 8:unsigned int" [],w]]]],pay] => do
    let (out,unit) ← unitCall (← failedDebit pay)
    guard (offset off && bits n && length span len && bits m && widened "width" w && extent "width" out)
    return unit
  | _ => none

private def pad : Tree → Option Nat
  | .node "DeclStmt" [.node "VarDecl padding:size_t" [.node "BinaryOperator -:size_t" [w,units]]] => do
    let (n,unit) ← unitCall units
    guard (extent "width" w && bits n)
    return unit
  | _ => none

private def clear : Tree → Bool
  | .node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(void *, int, unsigned long)"
        [.node "DeclRefExpr FunctionDecl memset:void *(void *, int, unsigned long)" []],
      .node "ImplicitCastExpr BitCast:void *" [dst],.node "IntegerLiteral 0:int" [],n] =>
    array "result" 255 dst && padding n
  | _ => false

/-- A zero length short-circuits the copy, including both pointer additions. -/
private def copy : Tree → Bool
  | .node "CompoundStmt" [.node "IfStmt" [len,.node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(void *, const void *, unsigned long)"
        [.node "DeclRefExpr FunctionDecl memcpy:void *(void *, const void *, unsigned long)" []],
      .node "ImplicitCastExpr BitCast:void *" [.node "BinaryOperator +:uint8_t *" [dst,p]],
      .node "ImplicitCastExpr BitCast:const void *" [.node "BinaryOperator +:const uint8_t *" [src,
        .node "BinaryOperator /:size_t" [off,.node "ImplicitCastExpr IntegralCast:size_t"
          [.node "IntegerLiteral 8:int" []]]]],
      .node "ImplicitCastExpr IntegralCast:unsigned long" [n]]]] =>
    loaded "length" "uint8_t" len && array "result" 255 dst && padding p &&
      data span src && offset off && loaded "length" "uint8_t" n
  | _ => false

private def remainder : Tree → Bool
  | .node "BinaryOperator %:size_t" [n,.node "ImplicitCastExpr IntegralCast:size_t"
      [.node "IntegerLiteral 8:int" []]] => bits n
  | _ => false

private def step : Tree → Option Nat
  | .node "DeclStmt" [.node "VarDecl n:unsigned int" [.node "ConditionalOperator:unsigned int"
      [test,.node "CStyleCastExpr IntegralCast:unsigned int" [n],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [width]]]] => do
    guard (remainder test && remainder n)
    number width
  | _ => none

private def store : Tree → Bool
  | .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [out,i],
      .node "CallExpr:uint8_t" [
        .node "ImplicitCastExpr FunctionToPointerDecay:uint8_t (*)(RsSpan, size_t, unsigned int)"
          [.node "DeclRefExpr FunctionDecl field:uint8_t (RsSpan, size_t, unsigned int)" []],v,off,n]] =>
    array "result" 255 out && loaded "i" "size_t" i && load "RsSpan" span v &&
      offset off && loaded "n" "unsigned int" n
  | _ => false

private def loop : Tree → Option Nat
  | .node "CompoundStmt" [.node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:size_t" [p]],.node "Empty" [],
      .node "BinaryOperator <:int" [i,w],.node "UnaryOperator ++:size_t" [.node "DeclRefExpr VarDecl i:size_t" []],
      .node "CompoundStmt" [width,write,
        .node "CompoundAssignOperator +=:size_t" [pos,.node "ImplicitCastExpr IntegralCast:size_t" [x]],
        .node "CompoundAssignOperator -=:size_t" [len,.node "ImplicitCastExpr IntegralCast:size_t" [y]]]]] => do
    guard (padding p && loaded "i" "size_t" i && extent "width" w && store write &&
      variableRef "offset" "size_t" pos && variableRef "bits" "size_t" len &&
      loaded "n" "unsigned int" x && loaded "n" "unsigned int" y)
    step width
  | _ => none

structure Rules where
  selector : UInt8
  indexed : UInt8
  bytes : UInt8
  chargeWidth : Nat
  paddingWidth : Nat
  whole : Nat

def decode (tree : Tree) : Option Rules := do
  let [.node "DeclStmt" [.node "VarDecl flags:uint8_t" [],.node "VarDecl start:uint8_t" [],
         .node "VarDecl length:uint8_t" [],.node "VarDecl width:uint8_t" [],.node "VarDecl result:uint8_t[255]" []],
       .node "DeclStmt" [.node "VarDecl value:RsSpan" []],check,
       .node "DeclStmt" [.node "VarDecl offset:size_t" [start]],ordinal,kind,n,off,bounds,leading,zero,
       .node "IfStmt" [test,bytes,fields],.node "ReturnStmt" [write]] ← handler "slice" tree | none
  guard (extent "start" start && bitCount n && scale off && clear zero && byteMode test && copy bytes &&
    extent "width" (← writeSpan (array "result" 255) write))
  return ⟨(← input (← DirectoryLoop.reject check)).toUInt8,(← adjust ordinal).toUInt8,
    (← mode kind).toUInt8,← charge (← DirectoryLoop.reject bounds),← pad leading,← loop fields⟩

theorem decoded : (decode Value.importedSlice).isSome = true := by rfl
def rules := (decode Value.importedSlice).get decoded

theorem round_trip : decode (Value.slice.tree false) = some rules := by
  rw [← Value.slice_source]
  exact (Option.some_get decoded).symm

theorem masks : rules = ⟨63,64,128,8,8,8⟩ := by rfl

def bytes (flags : UInt8) := flags &&& rules.bytes != 0

theorem bytes_eq (flags : UInt8) : bytes flags = decide (flags ≥ 128) := by
  have table : ∀ i : Fin 256, bytes i.val.toUInt8 = decide (i.val.toUInt8 ≥ 128) := by
    rw [show bytes = (fun f => f &&& 128 != 0) from rfl]
    decide +kernel
  simpa using table ⟨_, flags.toNat_lt⟩

/-- Byte-mode offsets are scaled after the optional ordinal adjustment.
The multiplication itself has unsigned-int type, even on LP64. -/
theorem extent_safe (start ordinal len : UInt8) :
    ordinal.toNat * len.toNat < 2^32 ∧
    (start.toNat + ordinal.toNat * len.toNat) * 8 + 8 * len.toNat < 2^32 := by
  have product := Nat.mul_le_mul (Nat.le_of_lt_succ ordinal.toNat_lt)
    (Nat.le_of_lt_succ len.toNat_lt)
  have := start.toNat_lt
  have := len.toNat_lt
  omega

theorem padding_safe {bits : Nat} (width : UInt8) (room : bits ≤ 8 * width.toNat) :
    let bytes := (bits + (rules.paddingWidth - 1)) / rules.paddingWidth
    bytes ≤ width.toNat ∧ width.toNat - bytes + bytes ≤ 255 := by
  rw [masks]
  dsimp only
  have := width.toNat_lt
  omega

end RegScript.CSource.ValueSlice

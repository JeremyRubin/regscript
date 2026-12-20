import RegScript.CSource.Value.Operands
import RegScript.ValueSource

namespace RegScript.CSource.ValueField
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

structure Rules where
  available : Nat
  modulus : Nat
  divisor : Nat
  next : Nat
  remaining : Nat

private def bit := load "size_t" (param "bit" "size_t")
private def width := load "unsigned int" (param "width" "unsigned int")
private def avail := loaded "avail" "unsigned int"
private def extra := loaded "extra" "unsigned int"
private def value := variableRef "value" "unsigned int"
private def byteIndex := byteAt (param "data" "RsSpan")

private def start : Tree → Option (Nat × Nat)
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "BinaryOperator -:size_t"
      [a,.node "BinaryOperator %:size_t" [pos,n]]] => do
    guard (bit pos)
    return (← size a, ← size n)
  | _ => none

private def divisor : Tree → Option Nat
  | .node "BinaryOperator /:size_t" [pos,n] => do
    guard (bit pos)
    size n
  | _ => none

private def short : Tree → Bool
  | .node "CompoundAssignOperator >>=:unsigned int" [v,.node "BinaryOperator -:unsigned int" [a,w]] =>
    value v && avail a && width w
  | _ => false

/-- The second byte is promoted to signed int before the right shift.
The result converts back to unsigned before the two parts are joined. -/
private def spanning (d : Nat) : Tree → Option (Nat × Nat)
  | .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl extra:unsigned int" [.node "BinaryOperator -:unsigned int" [w,a]]],
      .node "BinaryOperator =:unsigned int" [dst,.node "BinaryOperator |:unsigned int" [
        .node "BinaryOperator <<:unsigned int" [v,e],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "BinaryOperator >>:int" [
          .node "ImplicitCastExpr IntegralCast:int" [byte],
          .node "BinaryOperator -:unsigned int" [.node "ImplicitCastExpr IntegralCast:unsigned int" [n],f]]]]]] => do
    let .node "BinaryOperator +:size_t" [idx,inc] ← byteIndex byte | none
    guard (width w && avail a && value dst && load "unsigned int" value v && extra e && extra f)
    guard ((← divisor idx) = d)
    return (← size inc,← number n)
  | _ => none

private def masked : Tree → Bool
  | .node "ReturnStmt" [.node "CStyleCastExpr IntegralCast:uint8_t" [
      .node "BinaryOperator &:unsigned int" [v,.node "BinaryOperator -:unsigned int" [
        .node "BinaryOperator <<:unsigned int" [.node "IntegerLiteral 1:unsigned int" [],w],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "IntegerLiteral 1:int" []]]]]] =>
    load "unsigned int" value v && width w
  | _ => false

def decode : Tree → Option Rules
  | .node "FunctionDecl static field:uint8_t (RsSpan, size_t, unsigned int)" [
      .node "ParmVarDecl data:RsSpan" [],.node "ParmVarDecl bit:size_t" [],
      .node "ParmVarDecl width:unsigned int" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl avail:unsigned int" [init]],
        .node "DeclStmt" [.node "VarDecl value:unsigned int" [
          .node "ImplicitCastExpr IntegralCast:unsigned int" [byte]]],
        .node "IfStmt" [.node "BinaryOperator <=:int" [w,a],one,two],ret]] => do
    let (total,modulus) ← start init
    let d ← divisor (← byteIndex byte)
    guard (width w && avail a && short one && masked ret)
    let (inc,remaining) ← spanning d two
    return ⟨total,modulus,d,inc,remaining⟩
  | _ => none

theorem decoded : (decode Value.importedField).isSome = true := by rfl
def rules := (decode Value.importedField).get decoded

theorem round_trip : decode (Value.field.tree false) = some rules := by
  rw [← Value.field_source]
  exact (Option.some_get decoded).symm

theorem geometry : rules = ⟨8,8,8,1,8⟩ := by rfl

/-- In the short branch the next address can already be one past the
input. Only the spanning branch is allowed to dereference it. -/
theorem accesses {bit w len : Nat} (one : 1 ≤ w) (eight : w ≤ 8) (fits : bit+w ≤ 8*len) :
    let avail := rules.available - bit % rules.modulus
    let idx := bit / rules.divisor
    idx < len ∧ w < 32 ∧
      (w ≤ avail → avail-w < 32) ∧
      (avail < w → idx + rules.next < len ∧ w-avail < 32 ∧
        w-avail ≤ rules.remaining ∧ rules.remaining-(w-avail) < 32) := by
  rw [geometry]
  dsimp only
  omega

end RegScript.CSource.ValueField

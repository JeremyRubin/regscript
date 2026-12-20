import RegScript.CSource.Policy.Operands
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.PolicyLock
open PolicyOperand ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def input := param "param" "RsSpan"
private def len := length input
private def mode := load "unsigned int" (param "mode" "unsigned int")
private def amount := loaded "amount" "uint64_t"
private def sequence := loaded "s" "uint32_t"

private def limit : Tree → Option Nat
  | .node "BinaryOperator >:int" [n,max] => do
    guard (len n)
    castLiteral "size_t" max
  | _ => none

private def last (offset : Nat) : Tree → Option Nat
  | .node "BinaryOperator &:int" [x,mask] => do
    let .node "BinaryOperator -:size_t" [n,k] ← promotedAt input x | none
    guard (len n && (← castLiteral "size_t" k) == offset)
    literal mask
  | _ => none

/-- The length test guards the first byte read. The second read is
behind the short-circuit test for a single-byte number. -/
private def minimal : Tree → Option (Nat × Nat)
  | .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [n,.node "BinaryOperator ==:int"
      [a,.node "IntegerLiteral 0:int" []]],.node "BinaryOperator ||:int" [
        .node "BinaryOperator ==:int" [m,one],.node "UnaryOperator !:int" [b]]] => do
    guard (len n && len m && (← size one) == 1)
    return (← last 1 a,← last 2 b)
  | _ => none

private def nonnegative : Tree → Option Unit
  | .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(RsSpan, uint64_t *)"
        [.node "DeclRefExpr FunctionDecl script_number:_Bool (RsSpan, uint64_t *)" []],
      x,.node "UnaryOperator &:uint64_t *" [out]]],.node tag [a,mask]] => do
    guard (load "RsSpan" input x && variableRef "amount" "uint64_t" out && amount a &&
      tag == "BinaryOperator &:" ++ (← signBit mask))
  | _ => none

private def field (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node tag [v]] =>
    tag == "MemberExpr ->" ++ name ++ ":const uint32_t" &&
    load "const RsVerifier *" (param "v" "const RsVerifier *") v
  | _ => false

private def threshold := load "uint32_t" (variableRef "threshold" "const uint32_t")

private def active : Tree → Bool
  | .node "BinaryOperator !=:int" [s,.node "IntegerLiteral 4294967295:unsigned int" []] => sequence s
  | _ => false

private def enough : Tree → Bool
  | .node "BinaryOperator <=:int" [a,.node "ImplicitCastExpr IntegralCast:uint64_t" [x]] =>
    amount a && field "lock_time" x
  | _ => false

private def height : Tree → Bool
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
      .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [s,a],
        .node "BinaryOperator <:int" [t,k]]]] =>
    active s && enough a && field "lock_time" t && threshold k
  | _ => false

private def absoluteTime : Tree → Bool
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
      .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [s,
        .node "BinaryOperator <=:int" [.node "ImplicitCastExpr IntegralCast:uint64_t" [k],a]],t]]] =>
    active s && threshold k && amount a && enough t
  | _ => false

private def enabled : Tree → Option (Nat × Nat)
  | .node "BinaryOperator &&:int" [.node "BinaryOperator >=:int" [v,n],
      .node "UnaryOperator !:int" [.node "BinaryOperator &:unsigned int" [s,
        .node "BinaryOperator <<:unsigned int" [.node "IntegerLiteral 1:unsigned int" [],k]]]] => do
    guard (field "version" v && sequence s)
    return (← castLiteral "uint32_t" n,← literal k)
  | _ => none

private def sameUnits : Tree → Option Nat
  | .node "BinaryOperator ==:int" [.node "BinaryOperator &:uint32_t" [
      .node "BinaryOperator >>:uint32_t" [s,shift],one],.node "CStyleCastExpr IntegralCast:unsigned int" [
        .node "BinaryOperator ==:int" [k,.node "ImplicitCastExpr IntegralCast:unsigned int"
          [.node "DeclRefExpr EnumConstantDecl P_REL_TIME512:int" []]]]] => do
    guard (sequence s && (← castLiteral "uint32_t" one) == 1 && mode k)
    literal shift
  | _ => none

private def relative : Tree → Option (Nat × Nat × Nat × Nat)
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
      .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [test,units],
        .node "BinaryOperator <=:int" [a,.node "ImplicitCastExpr IntegralCast:uint64_t" [
          .node "BinaryOperator &:uint32_t" [s,mask]]]]]] => do
    let (version,disable) ← enabled test
    guard (amount a && sequence s)
    return (version,disable,← sameUnits units,← castLiteral "uint32_t" mask)
  | _ => none

structure Format where
  bytes : Nat
  magnitudeMask : Nat
  signMask : Nat
  threshold : Nat
  version : Nat
  disable : Nat
  clock : Nat
  unitsMask : Nat

def decode : Tree → Option Format
  | .node "FunctionDecl static timelock:_Bool (const RsVerifier *, unsigned int, RsSpan)" [
      .node "ParmVarDecl v:const RsVerifier *" [],.node "ParmVarDecl mode:unsigned int" [],
      .node "ParmVarDecl param:RsSpan" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl amount:uint64_t" []],check,canonical,read,
        .node "DeclStmt" [.node "VarDecl s:uint32_t" [s]],
        .node "DeclStmt" [.node "VarDecl threshold:const uint32_t" [t]],
        .node "SwitchStmt" [m,.node "CompoundStmt" [h,a,r,z]]]] => do
    let (mag,sign) ← minimal (← DirectoryLoop.reject canonical)
    nonnegative (← DirectoryLoop.reject read)
    guard (field "sequence" s && mode m && fallback z &&
      height (← arm "P_ABS_HEIGHT" h) && absoluteTime (← arm "P_ABS_TIME" a))
    let (v,d,c,u) ← relative (← arm "P_REL_TIME512" (← arm "P_REL_BLOCKS" r))
    return ⟨← limit (← DirectoryLoop.reject check),mag,sign,← castLiteral "uint32_t" t,v,d,c,u⟩
  | _ => none

theorem decoded : (decode Policy.importedTimelock).isSome = true := by rfl
def format := (decode Policy.importedTimelock).get decoded

theorem round_trip (abi : WordABI) : decode (Policy.timelock.tree false abi) = some format := by
  cases abi <;> rfl

theorem number : format.bytes = 5 ∧ format.magnitudeMask = 127 ∧ format.signMask = 128 := ⟨rfl,rfl,rfl⟩
theorem boundary : format.threshold = 500000000 := by rfl
theorem fields : format.version = 2 ∧ format.disable = 31 ∧ format.clock = 22 ∧
    format.unitsMask = 65535 := ⟨rfl,rfl,rfl,rfl⟩

theorem shifts : format.disable < 32 ∧ format.clock < 32 := by
  rw [fields.2.1, fields.2.2.1]
  decide

end RegScript.CSource.PolicyLock

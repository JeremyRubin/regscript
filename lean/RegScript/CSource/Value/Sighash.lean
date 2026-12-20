import RegScript.CSource.Value.Calls
import RegScript.CSource.Clang.Equality
import RegScript.Verifier.Source.Value

namespace RegScript.CSource.Sighash
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def read : Tree → Option Nat
  | .node "BinaryOperator ||:int" [flag,pay] => do
    guard (readByte "flag" flag)
    size (← failedDebit pay)
  | _ => none

private def assign : Tree → Bool
  | .node "BinaryOperator =:unsigned int" [i,f] => variableRef "index" "unsigned int" i && widened "flag" f
  | _ => false

private def shiftFlag : Tree → Option Nat
  | .node "BinaryOperator =:unsigned int" [i,.node "BinaryOperator +:unsigned int" [
      .node "BinaryOperator -:unsigned int" [f,.node "IntegerLiteral 129:unsigned int" []],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [bias]]] => do
    guard (variableRef "index" "unsigned int" i && widened "flag" f)
    number bias
  | _ => none

private def selectIndex : Tree → Option (Nat × Nat × Nat × Nat)
  | .node "IfStmt" [.node "BinaryOperator <=:int" [x,a],direct,
      .node "IfStmt" [.node "BinaryOperator &&:int" [
        .node "BinaryOperator >=:int" [y,b],.node "BinaryOperator <=:int" [z,c]],adjust,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 0:int" []]]]] => do
    guard (promoted "flag" x && assign direct && promoted "flag" y && promoted "flag" z)
    let first ← number b
    guard (first = 129)
    return (← number a,first,← number c,← shiftFlag adjust)
  | _ => none

private def verifier : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:const RsVerifier *" [
      .node "MemberExpr ->v:const RsVerifier *" [m]] => DirectoryLoop.machine m
  | _ => false

private def callback : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:_Bool (*)(void *, uint8_t, uint32_t, uint8_t *)"
      [.node "MemberExpr ->sighash:_Bool (*const)(void *, uint8_t, uint32_t, uint8_t *)" [v]] => verifier v
  | _ => false

private def slot : Tree → Bool
  | .node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *" [.node "ArraySubscriptExpr:uint8_t[32]" [
      .node "ImplicitCastExpr ArrayToPointerDecay:uint8_t (*)[32]"
        [.node "MemberExpr ->digests:uint8_t[7][32]" [m]],i]] =>
    DirectoryLoop.machine m && loaded "index" "unsigned int" i
  | _ => false

private def miss : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [ptr],
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [fn,
        .node "ImplicitCastExpr LValueToRValue:void *" [.node "MemberExpr ->user:void *const" [v]],f,
        .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "MemberExpr ->site:uint32_t" [m]],dst]]] =>
    callback ptr && callback fn && verifier v && loaded "flag" "uint8_t" f &&
      DirectoryLoop.machine m && slot dst
  | _ => false

private def flags : Tree → Bool
  | .node "MemberExpr ->cached_flags:uint8_t" [m] => DirectoryLoop.machine m
  | _ => false

private def mask : Tree → Bool
  | .node "BinaryOperator <<:unsigned int" [.node "IntegerLiteral 1:unsigned int" [],i] =>
    loaded "index" "unsigned int" i
  | _ => false

/-- The same index selects the hit bit, the mutable callback destination,
the installed bit and the final borrowed span. Failure precedes installation. -/
private def lookupBody : Tree → Option Unit
  | .node "IfStmt" [.node "UnaryOperator !:int" [.node "BinaryOperator &:unsigned int" [
      .node "ImplicitCastExpr IntegralCast:unsigned int" [value],test]],.node "CompoundStmt" [
        reject,.node "CompoundAssignOperator |= [int,int]:uint8_t" [target,
          .node "ImplicitCastExpr IntegralCast:int" [.node "CStyleCastExpr IntegralCast:uint8_t" [set]]]]] => do
    guard (load "uint8_t" flags value && mask test && miss (← DirectoryLoop.reject reject) &&
      flags target && mask set)
  | _ => none

private def fields (tree : Tree) : Option Value.SighashSpec := do
  let [.node "DeclStmt" [.node "VarDecl flag:uint8_t" []],check,
       .node "DeclStmt" [.node "VarDecl index:unsigned int" []],select,cache,
       .node "ReturnStmt" [write]] ← handler "sighash" tree | none
  let cost ← read (← DirectoryLoop.reject check)
  let (small,first,last,bias) ← selectIndex select
  lookupBody cache
  return ⟨cost,small,first,last,bias,← size (← writeSpan slot write)⟩

/-- Keep the structural reader independent of the generator. After it
checks the fixed statements, require the recovered fields to reproduce
every node of the input, including the two uses of the lower bound. -/
def decode (tree : Tree) : Option Value.SighashSpec :=
  (fields tree).filter fun spec => tree.same (spec.handler.tree false)

theorem rebuild {tree : Tree} {spec : Value.SighashSpec} (h : decode tree = some spec) :
    tree = spec.handler.tree false := by
  exact (Tree.same_iff _ _).mp (Option.filter_eq_some_iff.mp h).2

theorem decode_unique {t u : Tree} {spec : Value.SighashSpec}
    (ok : decode t = some spec) : decode u = some spec ↔ u = t := by
  exact ⟨fun other => (rebuild other).trans (rebuild ok).symm, fun eq => eq.symm ▸ ok⟩

theorem decoded : (decode Value.importedSighash).isSome = true := by
  rw [Value.sighash_source]
  rfl
def program := (decode Value.importedSighash).get decoded

theorem round_trip : decode (Value.sighash.tree false) = some program := by
  exact (decode_unique (Option.some_get decoded).symm).mpr Value.sighash_source.symm

theorem emitted : program.handler = Value.sighash := by rfl

theorem charge : program.cost = 25 := by rfl
theorem slot_ranges : program.smallLast = 3 ∧ program.largeFirst = 129 ∧
    program.largeLast = 131 ∧ program.bias = 4 := by exact ⟨rfl,rfl,rfl,rfl⟩
theorem digest_width : program.width = 32 := by rfl

end RegScript.CSource.Sighash

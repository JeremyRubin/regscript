import RegScript.CSource.Value.Calls
import RegScript.Verifier.Source.Value
import RegScript.CValueOps

namespace RegScript.CSource.ValueSum
open ValueOperand RestrictedC.Verifier

abbrev Term := UInt8 → UInt8 → UInt32

private def arg (t : Tree) : Option Term :=
  if loaded "x" "unsigned int" t then some fun x _ => x.toUInt32
  else if widened "pivot" t then some fun _ pivot => pivot.toUInt32
  else none

private def sub : Tree → Option Term
  | .node "BinaryOperator -:unsigned int" [a,b] => do
    let lhs ← arg a
    let rhs ← arg b
    return fun x p => lhs x p - rhs x p
  | _ => none

private def update : Tree → Option Term
  | .node "CompoundAssignOperator +=:unsigned int" [acc,.node "ConditionalOperator:unsigned int"
      [.node "BinaryOperator >=:int" [a,b],yes,no]] => do
    guard (variableRef "sum" "unsigned int" acc)
    let lhs ← arg a
    let rhs ← arg b
    let high ← sub yes
    let low ← sub no
    return fun x p => if rhs x p ≤ lhs x p then high x p else low x p
  | _ => none

private def span := variableRef "value" "RsSpan"

private def limit : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [v,p],w],test],pay] => do
    guard (operand "value" v && readByte "pivot" p && readByte "width" w &&
      length span (← failedDebit pay))
    longer "value" test
  | _ => none

structure Program where
  bound : Nat
  initial : UInt32
  term : Term

def decode (tree : Tree) : Option Program := do
  let [.node "DeclStmt" [.node "VarDecl value:RsSpan" []],
       .node "DeclStmt" [.node "VarDecl pivot:uint8_t" [],.node "VarDecl width:uint8_t" []],test,
       .node "DeclStmt" [.node "VarDecl sum:unsigned int" [
         .node "ImplicitCastExpr IntegralCast:unsigned int" [n]]],loop,.node "ReturnStmt" [write]] ←
    handler "sum_abs" tree | none
  let .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl x:unsigned int"
      [.node "ImplicitCastExpr IntegralCast:unsigned int" [x]]],add] ← counted (length span) loop | none
  let .node "ImplicitCastExpr IntegralCast:uint64_t" [sum] ← writeWord write | none
  guard (loaded "i" "size_t" (← byteAt span x) && loaded "sum" "unsigned int" sum)
  return ⟨← limit (← DirectoryLoop.reject test),(← number n).toUInt32,← update add⟩

theorem decoded : (decode Value.importedSumAbs).isSome = true := by rfl
def program := (decode Value.importedSumAbs).get decoded

theorem round_trip : decode (Value.sumAbs.tree false) = some program := by
  rw [← Value.sum_abs_source]
  exact (Option.some_get decoded).symm

theorem bound : program.bound = 64 := by rfl
theorem initial : program.initial = 0 := by rfl
theorem distance : program.term = VM.absTerm := by rfl

end RegScript.CSource.ValueSum

namespace RegScript.CSource.BaseValue
open VM

def sumLoop (v : Bytes) (pivot : UInt8) : UInt32 :=
  v.foldl (fun acc b => acc + ValueSum.program.term b pivot) ValueSum.program.initial

theorem sumLoop_exact (v : Bytes) (pivot : UInt8) (bound : v.length ≤ 64) :
    (sumLoop v pivot).toNat = absTotal v pivot := by
  have fold (bs : Bytes) (a : Nat) :
      bs.foldl (fun acc b => acc + absTerm b pivot) a.toUInt32 =
      (bs.foldl (fun acc b => acc + (absTerm b pivot).toNat) a).toUInt32 := by
    induction bs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, ← ih]
      congr 1
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_add, Nat.mod_add_mod]
  have small := absTotal_bound v pivot
  rw [sumLoop, ValueSum.initial, ValueSum.distance]
  rw [show (0 : UInt32) = (0 : Nat).toUInt32 from rfl, fold]
  exact UInt32.toNat_ofNat_of_lt' (by change absTotal v pivot < 2^32; omega)

end RegScript.CSource.BaseValue

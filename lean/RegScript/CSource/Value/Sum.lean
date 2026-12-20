import RegScript.CSource.Value.Calls
import RegScript.CSource.Value.Inverse
import RegScript.Verifier.Source.Value
import RegScript.CValueOps

namespace RegScript.CSource.ValueSum
open ValueOperand RestrictedC.Verifier

private def arg (t : Tree) : Option Value.SumInput :=
  if loaded "x" "unsigned int" t then some .sample
  else if widened "pivot" t then some .pivot
  else none

private def sub : Tree → Option Value.Difference
  | .node "BinaryOperator -:unsigned int" [a,b] => do
    return ⟨← arg a,← arg b⟩
  | _ => none

private def update : Tree → Option Value.SumTerm
  | .node "CompoundAssignOperator +=:unsigned int" [acc,.node "ConditionalOperator:unsigned int"
      [.node "BinaryOperator >=:int" [a,b],yes,no]] => do
    guard (variableRef "sum" "unsigned int" acc)
    return ⟨← arg a,← arg b,← sub yes,← sub no⟩
  | _ => none

private def span := variableRef "value" "RsSpan"

private def limit : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [v,p],w],test],pay] => do
    guard (operand "value" v && readByte "pivot" p && readByte "width" w &&
      length span (← failedDebit pay))
    longer "value" test
  | _ => none

private def fields (tree : Tree) : Option Value.SumSpec := do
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

def decode := decodeHandler fields Value.SumSpec.handler

private theorem arg_tree (input : Value.SumInput) :
    arg (input.expr.tree .ullong) = some input := by
  cases input <;> rfl

private theorem sub_tree (d : Value.Difference) :
    sub (d.expr.tree .ullong) = some d := by
  change (do return (⟨← arg (d.minuend.expr.tree .ullong),
    ← arg (d.subtrahend.expr.tree .ullong)⟩ : Value.Difference)) = _
  simp only [arg_tree,bind,pure,Option.bind_some]

private def increment (term : Value.SumTerm) :=
  Expr.update "+=" u u (.var "sum" u) term.expr

private theorem update_tree (term : Value.SumTerm) :
    update ((increment term).tree .ullong) = some term := by
  change (do
    return (⟨← arg (term.lhs.expr.tree .ullong), ← arg (term.rhs.expr.tree .ullong),
      ← sub (term.atLeast.expr.tree .ullong), ← sub (term.below.expr.tree .ullong)⟩ :
        Value.SumTerm)) = _
  simp only [arg_tree,sub_tree,bind,pure,Option.bind_some]

/-- Reconstruct the comparison and both ordered subtractions. -/
theorem decode_iff (tree : Tree) (spec : Value.SumSpec)
    (bound : readLiteral spec.bound = some spec.bound)
    (seed : readLiteral spec.initial.toNat = some spec.initial.toNat) :
    decode tree = some spec ↔ tree = spec.handler.tree false := by
  apply ValueOperand.decode_iff
  simp only [Value.SumSpec.handler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    let n ← readLiteral spec.bound
    let init ← readLiteral spec.initial.toNat
    return (⟨n,init.toUInt32,← update ((increment spec.term).tree .ullong)⟩ : Value.SumSpec)) = _
  simp only [bound,seed,update_tree,bind,pure,Option.bind_some,Nat.toUInt32,UInt32.ofNat_toNat]

theorem decoded : (decode Value.importedSumAbs).isSome = true := by
  rw [Value.sum_abs_source]
  rfl

def program := (decode Value.importedSumAbs).get decoded

theorem round_trip : decode (Value.sumAbs.tree false) = some program := by
  rw [← Value.sum_abs_source]
  exact (Option.some_get decoded).symm

theorem emitted : program.handler = Value.sumAbs := by rfl

def step (term : Value.SumTerm) (x pivot : UInt8) : UInt32 :=
  let get : Value.SumInput → UInt32 := fun input => match input with
    | .sample => x.toUInt32
    | .pivot => pivot.toUInt32
  let subtract (d : Value.Difference) := get d.minuend - get d.subtrahend
  if get term.rhs ≤ get term.lhs then subtract term.atLeast else subtract term.below

theorem bound : program.bound = 64 := by rfl
theorem initial : program.initial = 0 := by rfl
theorem distance : step program.term = VM.absTerm := by rfl

end RegScript.CSource.ValueSum

namespace RegScript.CSource.BaseValue
open VM

def sumLoop (v : Bytes) (pivot : UInt8) : UInt32 :=
  v.foldl (fun acc b => acc + ValueSum.step ValueSum.program.term b pivot) ValueSum.program.initial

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

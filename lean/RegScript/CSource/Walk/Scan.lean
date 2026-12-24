import RegScript.CSource.Walk.Routine
import RegScript.Verifier.Source.Batch

namespace RegScript.CSource.RoutineScan
open RestrictedC.Verifier.Batch (importedScanDequeRoutine)
open RoutineLoop (counter descriptor)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Plan where
  loop : RoutineLoop.Loop
  initial : Nat
  repeats : Nat → Nat → Nat
  branches : Nat → Nat → Nat
  conditionals : UInt32 → UInt32 → UInt32

private def field (name : String) : Tree → Bool
  | .node tag [p] => descriptor .scan p && tag == "MemberExpr ->" ++ name ++ ":unsigned int"
  | _ => false

private def resetValue : Tree → Option Nat
  | .node "BinaryOperator =:unsigned int" [a,.node "BinaryOperator =:unsigned int" [b,
      .node "ImplicitCastExpr IntegralCast:unsigned int" [n]]] => do
    guard (field "conditionals" a && field "repeats" b)
    return (← Walk.bit n).toNat
  | _ => none

private def localCount : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node "DeclRefExpr VarDecl conditionals:unsigned int" []] => true
  | _ => false

private def subtract : Tree → Option (UInt32 → UInt32 → UInt32)
  | .node op [a,b] => do
    guard (counter "depth" a && counter "loops" b)
    match op with
    | "BinaryOperator -:unsigned int" => return (· - ·)
    | "BinaryOperator +:unsigned int" => return (· + ·)
    | _ => none
  | _ => none

/-- The value selected by the comparison must be the one stored,
and the load and store must address the same descriptor field. -/
private def update (name : String) (read : Tree → Bool) : Tree → Option (Nat → Nat → Nat)
  | .node "IfStmt" [.node op [x,.node "ImplicitCastExpr LValueToRValue:unsigned int" [old]],
      .node "BinaryOperator =:unsigned int" [dest,y]] => do
    guard (field name old && field name dest && read x && read y)
    match op with
    | "BinaryOperator >:int" => return fun peak n => if n > peak then n else peak
    | "BinaryOperator <:int" => return fun peak n => if n < peak then n else peak
    | _ => none
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static scan_deque_routine:Outcome (Machine *, DequeRoutine *)" [
      .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl def:DequeRoutine *" [],
      .node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl s:WalkState" []],start,flag,reset,
        .node "WhileStmt" [test,.node "CompoundStmt" [
          .node "DeclStmt" [.node "VarDecl status:Outcome" [step]],check,repeats,
          .node "DeclStmt" [.node "VarDecl conditionals:unsigned int" [count]],branches]],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralCast:Outcome"
          [.node "DeclRefExpr EnumConstantDecl COMPLETE:int" []]]]] => do
    guard (RoutineLoop.setup .scan start flag)
    return ⟨← RoutineLoop.decodeScan test step check,← resetValue reset,
      ← update "repeats" (counter "loops") repeats,← update "conditionals" localCount branches,
      ← subtract count⟩
  | _ => none

theorem decoded : (decode importedScanDequeRoutine).isSome = true := by rfl

def plan := (decode importedScanDequeRoutine).get decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.scanDequeRoutine.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Batch.scan_deque_routine_source]
  exact (Option.some_get decoded).symm

theorem initial_eq : plan.initial = 0 := by rfl

theorem repeat_eq (peak n : Nat) : plan.repeats peak n = max peak n := by
  change (if n > peak then n else peak) = _
  split <;> omega

theorem branch_eq (peak n : Nat) : plan.branches peak n = max peak n := by
  change (if n > peak then n else peak) = _
  split <;> omega

theorem conditionals_eq (depth loops : UInt32) : plan.conditionals depth loops = depth - loops := by rfl

theorem reject_eq (tag : Driver.Status) : plan.loop.reject tag = false ↔ tag = .more := by
  cases tag <;> decide

theorem pending_eq (depth : UInt32) (pos limit : UInt64) :
    plan.loop.pending 0 depth.toNat pos limit = (depth != 0 || pos < limit) := by
  change (depth.toNat != 0 || pos < limit) = _
  have same : depth.toNat = 0 ↔ depth = 0 := @UInt32.toNat_inj depth 0
  have eq : (depth.toNat == 0) = (depth == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, same]
  simp only [bne, eq]

end RegScript.CSource.RoutineScan

import RegScript.CSource.Header.Packed
import RegScript.CSource.Header.Calls
import RegScript.RoutineDepth

namespace RegScript.CSource.HeaderBatch
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall

set_option maxRecDepth 8192

structure Plan where
  allows : Bool → Nat → Bool
  result : Bool → Driver.Status

private def condition : Expr → Option (Bool → Nat → Bool)
  | .op "&&" "int" x y => do
    let a ← condition x
    let b ← condition y
    return fun flag n => a flag n && b flag n
  | .unary "!" "int" flag => do
    guard (definition flag)
    return fun isDef _ => !isDef
  | .op op "int" n (.convert .integral "unsigned int" (.enumVal "MAX_REPEAT")) => do
    guard (counter "loops" n)
    match op with
    | "<" => return fun _ loops => decide (loops < RoutineDepth.repeatLimit)
    | "<=" => return fun _ loops => decide (loops ≤ RoutineDepth.repeatLimit)
    | _ => none
  | _ => none

private def service : Expr → Bool
  | .convert .integral "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, WalkState *, _Bool)"
        (.fn "deque_batch" "_Bool (Machine *, WalkState *, _Bool)")) [m,s,flag]) =>
    machine m && state s && scan flag
  | _ => false

def decode : Stmt → Option Plan
  | .branch (.op "==" "int" (.load (.param "header" "unsigned int"))
      (.convert .integral "unsigned int" (.num 0x5d "int"))) ret .absent => do
    let (.op "&&" "int" test call,result) ← HeaderOutcome.decision ret | none
    guard (service call)
    return ⟨← condition test,result⟩
  | _ => none

theorem decoded : (decode PackedArms.arms.batch).isSome = true := by rfl
def plan := (decode PackedArms.arms.batch).get decoded

theorem allows_eq (isDef : Bool) (loops : Nat) :
    plan.allows isDef loops = true ↔ !isDef ∧ loops < RoutineDepth.repeatLimit := by
  change (!isDef && decide (loops < RoutineDepth.repeatLimit)) = true ↔ _
  simp

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

end RegScript.CSource.HeaderBatch

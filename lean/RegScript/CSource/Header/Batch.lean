import RegScript.CSource.Header.Calls
import RegScript.RoutineDepth

namespace RegScript.CSource.HeaderBatch
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall

set_option maxRecDepth 8192

structure Plan where
  allows : Nat → Bool → Nat → Bool
  result : Bool → Driver.Status

private def condition : Expr → Option (Nat → Bool → Nat → Bool)
  | .op "&&" "int" x y => do
    let a ← condition x
    let b ← condition y
    return fun d flag n => a d flag n && b d flag n
  | .unary "!" "int" dst@(.load (.var ..)) => do
    guard (word "dst" dst)
    return fun d _ _ => d == 0
  | .unary "!" "int" flag => do
    guard (definition flag)
    return fun _ isDef _ => !isDef
  | .op op "int" n (.convert .integral "unsigned int" (.enumVal "MAX_REPEAT")) => do
    guard (counter "loops" n)
    match op with
    | "<" => return fun _ _ loops => decide (loops < RoutineDepth.repeatLimit)
    | "<=" => return fun _ _ loops => decide (loops ≤ RoutineDepth.repeatLimit)
    | _ => none
  | _ => none

private def service : Expr → Bool
  | .convert .integral "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, WalkState *, _Bool)"
        (.fn "deque_batch" "_Bool (Machine *, WalkState *, _Bool)")) [m,s,flag]) =>
    machine m && state s && scan flag
  | _ => false

def decode : Stmt → Option Plan
  | .branch kind ret .absent => do
    guard (kindIs "RS_DEQUE_BATCH" kind)
    let (.op "&&" "int" test call,result) ← HeaderOutcome.decision ret | none
    guard (service call)
    return ⟨← condition test,result⟩
  | _ => none

theorem decoded : (decode HeaderArms.arms.batch).isSome = true := by rfl
def plan := (decode HeaderArms.arms.batch).get decoded

theorem allows_eq (dst : Nat) (isDef : Bool) (loops : Nat) :
    plan.allows dst isDef loops = true ↔ dst = 0 ∧ !isDef ∧ loops < RoutineDepth.repeatLimit := by
  change (dst == 0 && !isDef && decide (loops < RoutineDepth.repeatLimit)) = true ↔ _
  simp [and_assoc]

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

end RegScript.CSource.HeaderBatch

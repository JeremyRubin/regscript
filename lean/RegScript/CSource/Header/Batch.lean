import RegScript.CSource.Header.Calls
import RegScript.RoutineDepth

namespace RegScript.CSource.HeaderBatch
open HeaderOperand

set_option maxRecDepth 8192

structure Plan where
  room : Nat → Bool
  result : Bool → Driver.Status

private def limit : Tree → Option (Nat → Bool)
  | .node test [n,.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "DeclRefExpr EnumConstantDecl MAX_REPEAT:int" []]] => do
    guard (Walk.counter "loops" n)
    match test with
    | "BinaryOperator <:int" => return fun loops => decide (loops < RoutineDepth.repeatLimit)
    | "BinaryOperator <=:int" => return fun loops => decide (loops ≤ RoutineDepth.repeatLimit)
    | _ => none
  | _ => none

private def service : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, WalkState *, _Bool)"
        [.node "DeclRefExpr FunctionDecl deque_batch:_Bool (Machine *, WalkState *, _Bool)" []],
      m,s,flag]] => DirectoryLoop.machine m && Walk.stateArg s && Walk.scanArg flag
  | _ => false

def decode : Tree → Option Plan
  | .node "IfStmt" [kind,ret] => do
    guard (kindIs "RS_DEQUE_BATCH" kind)
    let (test,result) ← decision ret
    let .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [
      .node "BinaryOperator &&:int" [.node "UnaryOperator !:int" [dst],
        .node "UnaryOperator !:int" [flag]],bound],call] := test | none
    guard (word "dst" dst && definition flag && service call)
    return ⟨← limit bound,result⟩
  | _ => none

theorem decoded : (decode HeaderArms.arms.batch).isSome = true := by rfl
def plan := (decode HeaderArms.arms.batch).get decoded

def allows (dst : Nat) (isDef : Bool) (loops : Nat) : Bool :=
  dst == 0 && !isDef && plan.room loops

theorem allows_eq (dst : Nat) (isDef : Bool) (loops : Nat) :
    allows dst isDef loops = true ↔ dst = 0 ∧ !isDef ∧ loops < RoutineDepth.repeatLimit := by
  have room : plan.room loops = true ↔ loops < RoutineDepth.repeatLimit := decide_eq_true_iff
  simp [allows,room,and_assoc]

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

end RegScript.CSource.HeaderBatch

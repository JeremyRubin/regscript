import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderInvoke
open HeaderOperand
open Driver (Status)

set_option maxRecDepth 8192

structure Plan where
  outside : Nat → Nat → Bool
  depth : Nat → Nat → Nat
  loops : Nat → Nat → Nat
  result : Bool → Status

private def localId : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl id:uint32_t" []] => true
  | _ => false

private def bounds : Tree → Option (Nat → Nat → Bool)
  | .node test [id,.node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node "MemberExpr ->routine_count:unsigned int" [d]]] => do
    guard (localId id && deques d)
    match test with
    | "BinaryOperator >=:int" => return fun i n => decide (i ≥ n)
    | "BinaryOperator >:int" => return fun i n => decide (i > n)
    | _ => none
  | _ => none

private def descriptor : Tree → Bool
  | .node "UnaryOperator &:const DequeRoutine *" [.node "ArraySubscriptExpr:const DequeRoutine" [
      .node "ImplicitCastExpr LValueToRValue:const DequeRoutine *"
        [.node "MemberExpr ->routines:const DequeRoutine *" [d]],id]] => deques d && localId id
  | _ => false

private def parameter (x : Tree) : Option (Nat → Nat → Nat) :=
  if Walk.counter "depth" x then some fun depth _ => depth
  else if Walk.counter "loops" x then some fun _ loops => loops
  else none

private def arguments : Tree → Option (Tree × Tree)
  | .node "BinaryOperator ||:int" [.node "ImplicitCastExpr IntegralCast:int" [scan],
      .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, const DequeRoutine *, unsigned int, unsigned int)"
          [.node "DeclRefExpr FunctionDecl call_deque_routine:_Bool (Machine *, const DequeRoutine *, unsigned int, unsigned int)" []],
        m,r,a,b]]] => do
    guard (Walk.scanArg scan && DirectoryLoop.machine m && descriptor r)
    return (a,b)
  | _ => none

def decode : Tree → Option Plan
  | .node "IfStmt" [kind,.node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl id:uint32_t" []],check,ret]] => do
    guard (kindIs "RS_DEQUE_CALL" kind)
    let .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [dst,.node "ImplicitCastExpr IntegralCast:int" [flag]],read],limit]
      ← reject check | none
    guard (word "dst" dst && definition flag && readFailed "rs_uleb32" "uint32_t" "id" read)
    let (test,result) ← decision ret
    let (a,b) ← arguments test
    return ⟨← bounds limit,← parameter a,← parameter b,result⟩
  | _ => none

theorem decoded : (decode HeaderArms.arms.call).isSome = true := by rfl
def plan := (decode HeaderArms.arms.call).get decoded

/-- The ID is read only for an eligible call. The check against the
routine count precedes even the scan-only success path. -/
def read (dst : Nat) (isDef : Bool) (count : Nat) (uleb : α → Option (Nat × α)) (r : α) :
    Option (Nat × α) := do
  if dst != 0 || isDef then none else
    let (i,next) ← uleb r
    if plan.outside i count then none else return (i,next)

theorem outside_eq (i n : Nat) : plan.outside i n = true ↔ n ≤ i := by
  exact decide_eq_true_iff

theorem read_eq (dst : Nat) (isDef : Bool) (count : Nat) (uleb : α → Option (Nat × α)) (r : α) :
    read dst isDef count uleb r = (do
      guard (dst = 0 ∧ !isDef)
      let (i,next) ← uleb r
      guard (i < count)
      return (i,next)) := by
  cases isDef <;> by_cases zero : dst = 0 <;>
    simp [read,guard,zero,bind,failure]
  cases uleb r with
  | none => rfl
  | some v =>
    obtain ⟨i,t⟩ := v
    by_cases valid : i < count <;> simp [outside_eq,valid,Nat.not_le.mpr,Nat.not_lt.mp]

theorem arguments_eq (depth loops : Nat) :
    (plan.depth depth loops,plan.loops depth loops) = (depth,loops) := by rfl

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

/-- Interpret the return expression after the checked read. An absent
descriptor denotes an undefined access, distinct from a rejected call. -/
def finish (scan : Bool) (routines : List δ) (id depth loops : Nat)
    (call : δ → Nat → Nat → Bool) : Option Status := do
  if scan then return plan.result true
  let routine ← routines[id]?
  return plan.result (call routine (plan.depth depth loops) (plan.loops depth loops))

theorem finish_eq {dst : Nat} {isDef : Bool} {uleb : α → Option (Nat × α)} {r t : α}
    {routines : List δ} {id : Nat} (checked : read dst isDef routines.length uleb r = some (id,t))
    (scan : Bool) (depth loops : Nat) (call : δ → Nat → Nat → Bool) :
    ∃ routine, routines[id]? = some routine ∧ finish scan routines id depth loops call =
      some (if scan || call routine depth loops then .complete else .invalid) := by
  unfold read at checked
  split at checked
  · contradiction
  simp only [bind,Option.bind_eq_some_iff] at checked
  obtain ⟨⟨i,next⟩,_,found⟩ := checked
  split at found
  · contradiction
  rename_i within
  cases found
  have valid : i < routines.length := Nat.lt_of_not_ge (mt (outside_eq _ _).mpr within)
  have hit : routines[i]? = some routines[i] := List.getElem?_eq_getElem valid
  refine ⟨routines[i],hit,?_⟩
  cases scan <;> simp [finish,hit,result_eq,
    (Prod.mk.inj (arguments_eq depth loops)).1,(Prod.mk.inj (arguments_eq depth loops)).2]

end RegScript.CSource.HeaderInvoke

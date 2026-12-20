import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderInvoke
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall
open Driver (Status)

set_option maxRecDepth 8192

structure Plan where
  blocked : Nat → Bool → Bool
  outside : Nat → Nat → Bool
  depth : Nat → Nat → Nat
  loops : Nat → Nat → Nat
  result : Bool → Status

private def localId : Expr → Bool
  | .load (.var "id" "uint32_t") => true
  | _ => false

private def deques : Expr → Bool
  | .load (.arrow "deques" "Deques *" m) => machine m
  | _ => false

private def forbidden : Expr → Option (Nat → Bool → Bool)
  | .op "||" "int" x y => do
    let a ← forbidden x
    let b ← forbidden y
    return fun d flag => a d flag || b d flag
  | .convert .integral "int" flag => do
    guard (definition flag)
    return fun _ isDef => isDef
  | e => do
    guard (word "dst" e)
    return fun dst _ => dst != 0

private def bounds : Expr → Option (Nat → Nat → Bool)
  | .op op "int" id (.load (.arrow "routine_count" "unsigned int" d)) => do
    guard (localId id && deques d)
    match op with
    | ">=" => return fun i n => decide (i ≥ n)
    | ">" => return fun i n => decide (i > n)
    | _ => none
  | _ => none

private def descriptor : Expr → Bool
  | .unary "&" "const DequeRoutine *" (.index "const DequeRoutine"
      (.load (.arrow "routines" "const DequeRoutine *" d)) id) => deques d && localId id
  | _ => false

private def parameter (x : Expr) : Option (Nat → Nat → Nat) :=
  if counter "depth" x then some fun depth _ => depth
  else if counter "loops" x then some fun _ loops => loops
  else none

private def arguments : Expr → Option (Expr × Expr)
  | .op "||" "int" (.convert .integral "int" flag)
      (.convert .integral "int" (.call "_Bool"
        (.convert .function "_Bool (*)(Machine *, const DequeRoutine *, unsigned int, unsigned int)"
          (.fn "call_deque_routine" "_Bool (Machine *, const DequeRoutine *, unsigned int, unsigned int)"))
        [m,r,a,b])) => do
    guard (scan flag && machine m && descriptor r)
    return (a,b)
  | _ => none

def decode : Stmt → Option Plan
  | .branch kind (.block [.declare [⟨"id","uint32_t",none,none,false⟩],check,ret]) .absent => do
    guard (kindIs "RS_DEQUE_CALL" kind)
    let .op "||" "int" (.op "||" "int" eligibility getId) limit ← HeaderOutcome.reject check | none
    guard (readFailed "rs_uleb32" "uint32_t" "id" getId)
    let (test,result) ← HeaderOutcome.decision ret
    let (a,b) ← arguments test
    return ⟨← forbidden eligibility,← bounds limit,← parameter a,← parameter b,result⟩
  | _ => none

theorem decoded : (decode HeaderArms.arms.call).isSome = true := by rfl
def plan := (decode HeaderArms.arms.call).get decoded

/-- The ID is read only for an eligible call. The check against the
routine count precedes even the scan-only success path. -/
def read (dst : Nat) (isDef : Bool) (count : Nat) (uleb : α → Option (Nat × α)) (r : α) :
    Option (Nat × α) := do
  if plan.blocked dst isDef then none else
    let (i,next) ← uleb r
    if plan.outside i count then none else return (i,next)

theorem blocked_eq (dst : Nat) (isDef : Bool) :
    plan.blocked dst isDef = (dst != 0 || isDef) := by rfl

theorem outside_eq (i n : Nat) : plan.outside i n = true ↔ n ≤ i := by
  exact decide_eq_true_iff

theorem read_eq (dst : Nat) (isDef : Bool) (count : Nat) (uleb : α → Option (Nat × α)) (r : α) :
    read dst isDef count uleb r = (do
      guard (dst = 0 ∧ !isDef)
      let (i,next) ← uleb r
      guard (i < count)
      return (i,next)) := by
  cases isDef <;> by_cases zero : dst = 0 <;>
    simp [read,blocked_eq,guard,zero,bind,failure]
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

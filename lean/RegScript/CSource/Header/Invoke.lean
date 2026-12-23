import RegScript.CSource.Header.Packed
import RegScript.CSource.Header.Completion
import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderInvoke
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall
open Driver (Status)

set_option maxRecDepth 8192

structure Plan where
  blocked : Bool → Bool
  outside : Nat → Nat → Bool
  depth : Nat → Nat → Nat
  loops : Nat → Nat → Nat
  result : Bool → Status

private def localId : Expr → Bool
  | .load (.var "id" "uint8_t") => true
  | _ => false

private def deques : Expr → Bool
  | .load (.arrow "deques" "Deques *" m) => machine m
  | _ => false

private def bounds : Expr → Option (Nat → Nat → Bool)
  | .op op "int" (.convert .integral "unsigned int" id) (.load (.arrow "routine_count" "unsigned int" d)) => do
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
  | .branch (.op "==" "int" (.load (.param "header" "unsigned int"))
      (.convert .integral "unsigned int" (.num 0x5c "int"))) (.block [.declare [⟨"id","uint8_t",none,none,false⟩],check,ret]) .absent => do
    let .op "||" "int" (.op "||" "int" eligibility getId) limit ← HeaderOutcome.reject check | none
    let .convert .integral "int" flag := eligibility | none
    guard (definition flag && readFailed "rs_byte" "uint8_t" "id" getId)
    let (test,result) ← HeaderOutcome.decision ret
    let (a,b) ← arguments test
    return ⟨fun isDef => isDef,← bounds limit,← parameter a,← parameter b,result⟩
  | _ => none

theorem decoded : (decode PackedArms.arms.call).isSome = true := by rfl
def plan := (decode PackedArms.arms.call).get decoded

/-- The ID is read only for an eligible call. The check against the
routine count precedes even the scan-only success path. -/
def read (isDef : Bool) (count : Nat) (readByte : α → Option (Nat × α)) (r : α) :
    Option (Nat × α) := do
  if plan.blocked isDef then none else
    let (i,next) ← readByte r
    if plan.outside i count then none else return (i,next)

theorem blocked_eq (isDef : Bool) :
    plan.blocked isDef = isDef := by rfl

theorem outside_eq (i n : Nat) : plan.outside i n = true ↔ n ≤ i := by
  exact decide_eq_true_iff

theorem read_eq (isDef : Bool) (count : Nat) (readByte : α → Option (Nat × α)) (r : α) :
    read isDef count readByte r = (do
      guard (!isDef)
      let (i,next) ← readByte r
      guard (i < count)
      return (i,next)) := by
  cases isDef <;>
    simp [read,blocked_eq,guard,bind,failure]
  cases readByte r with
  | none => rfl
  | some v =>
    obtain ⟨i,t⟩ := v
    by_cases valid : i < count <;> simp [outside_eq,valid,Nat.not_le.mpr,Nat.not_lt.mp]

theorem arguments_eq (depth loops : Nat) :
    (plan.depth depth loops,plan.loops depth loops) = (depth,loops) := by rfl

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

/-- In execution mode a descriptor must exist before the call. The
service receives a bounded index into the admitted directory. Missing
descriptors give no execution, while a helper may return failure. -/
def Plan.finish (p : Plan) (count id depth loops : Nat)
    (call : Fin count → Nat → Nat → Option σ) : Option (Option σ) := do
  if valid : id < count then
    return HeaderCompletion.execute p.result
      (call ⟨id,valid⟩ (p.depth depth loops) (p.loops depth loops))
  else none

theorem finish_eq {count id : Nat} (valid : id < count) (depth loops : Nat)
    (call : Fin count → Nat → Nat → Option σ) :
    plan.finish count id depth loops call = some (call ⟨id,valid⟩ depth loops) := by
  have args := Prod.mk.inj (arguments_eq depth loops)
  simp only [Plan.finish,valid,↓reduceDIte,args.1,args.2,HeaderCompletion.execute_eq result_eq]
  rfl

end RegScript.CSource.HeaderInvoke

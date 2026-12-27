import RegScript.CSource.Fault.ControlTrace
import RegScript.CSource.Fault.Library
import RegScript.CSource.Fault.Primitives

namespace RegScript.CSource.Fault
open RestrictedC.Verifier (Program Binding)

/-- External assumptions about storage and the host. A new frame binds
parameters in fresh storage. Blocks discard their locals on exit. The
release's static bindings have constant initializers. -/
structure Runtime (σ : Type) extends Objects σ, Library σ where
  frame : Program → State σ → Option (State σ)
  enter : State σ → Option (State σ)
  leave : State σ → Option (State σ)
  reserve : Binding → State σ → Option (Address × State σ)
  constant : Binding → Value → State σ → Option (State σ)
  callback : Nat → List Value → State σ → Option (Value × State σ)

abbrev Resolve := String → Nat → Option Program
abbrev Invoke (σ : Type) := Program → List Value → State σ → Option (Value × State σ)

namespace Runtime
variable {σ : Type} (rt : Runtime σ)

def declare (b : Binding) (v : Option Value) (s : State σ) : Option (State σ) := do
  if b.isStatic then return ← rt.constant b (← v) s
  let (a,r) ← rt.reserve b s
  let some x := v | return r
  return {r with memory := ← rt.abi.store r.memory a b.ty x}

def bindArgs (rt : Runtime σ) : List Binding → List Value → State σ → Option (State σ)
  | [], [], s => some s
  | b::bs, x::xs, s => do rt.bindArgs bs xs (← rt.declare b (some x) s)
  | _, _, _ => none

def control (call : Call σ) : Control (State σ) Value where
  eval e := (rt.steps call).run (compile e)
  truth := Value.truth
  equal x y := do
    let .num n := x | none
    let .num k := y | none
    return n == (← Integer.cast "unsigned int" k)
  declare := rt.declare
  enter := rt.enter
  leave := rt.leave

def dispatch (resolve : Resolve) (recall : Invoke σ) : Call σ
  | .fn n, args, s =>
    match resolve n args.length with
    | some p => recall p args s
    | none => rt.toLibrary.call n args s
  | .callback id, args, s => rt.callback id args s
  | _, _, _ => none

def result (p : Program) : Flow Value → Option Value
  | .normal | .ret none => if p.result == "void" then some .void else none
  | .ret (some v) => some v
  | .next | .stop => none

/-- Depth limits recursive calls. Fuel limits the control interpreter
in each frame. Neither limit can be mistaken for a C return value. -/
def invoke (rt : Runtime σ) (resolve : Resolve) (fuel : Nat) : Nat → Invoke σ
  | 0, _, _, _ => none
  | n+1, p, args, s => do
    let start ← rt.bindArgs p.params args (← rt.frame p s)
    let call := rt.dispatch resolve (rt.invoke resolve fuel n)
    let (flow,finish) ← (rt.control call).run fuel p.body start
    return (← result p flow,← rt.leave finish)

theorem direct (resolve : Resolve) (recall : Invoke σ) (name : String) (args : List Value)
    (s : State σ) {p : Program} (found : resolve name args.length = some p) :
    rt.dispatch resolve recall (.fn name) args s = recall p args s := by
  simp [dispatch,found]

/-- Every successful body execution has a replay with checked
derivations for every reached expression and evaluated subexpression. -/
def Covered (call : Call σ) (fuel : Nat) (p : Program) (s : State σ)
    (flow : Flow Value) (t : State σ) : Prop :=
  ∃ events, (rt.control call).traced.run fuel p.body (s,[]) = some (flow,t,events) ∧
    ∀ x ∈ events, (compile x.expr).restore = some x.expr ∧
      (rt.steps call).Covers (compile x.expr) x.before x.value x.after

theorem covered {resolve : Resolve} {fuel depth : Nat} {p : Program}
    {args : List Value} {s t : State σ} {v : Value}
    (ok : rt.invoke resolve fuel depth p args s = some (v,t)) :
    ∃ n frame start flow finish, depth = n+1 ∧ rt.frame p s = some frame ∧
      rt.bindArgs p.params args frame = some start ∧
      rt.Covered (rt.dispatch resolve (rt.invoke resolve fuel n)) fuel p start flow finish ∧
      result p flow = some v ∧ rt.leave finish = some t := by
  cases depth with
  | zero => simp [invoke] at ok
  | succ n =>
    simp only [invoke,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨frame,h,initial,entry,⟨flow,finish⟩,run,w,ret,r,exit,eq⟩ := ok
    cases eq
    refine ⟨n,frame,initial,flow,finish,rfl,h,entry,?_,ret,exit⟩
    exact Control.trace_run _ (fun e s v t =>
      (compile e).restore = some e ∧ (rt.steps (rt.dispatch resolve
        (rt.invoke resolve fuel n))).Covers (compile e) s v t)
      (fun e _ _ _ step => ⟨lossless e,Steps.complete _ _ step⟩) run

end Runtime
end RegScript.CSource.Fault

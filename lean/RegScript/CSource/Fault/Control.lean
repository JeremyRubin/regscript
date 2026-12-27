import RegScript.Verifier.IR

namespace RegScript.CSource.Fault
open RestrictedC.Verifier (Stmt Expr Binding)

/-- Break and continue are still pending until the enclosing switch or
loop consumes them. A void return is distinct from falling through. -/
inductive Flow (V : Type) where
  | normal | stop | next | ret (value : Option V)

/-- The expression model supplies C truth and case equality (including
integer promotions). Enum constants are resolved by name. The storage
model handles scope exit, static storage and indeterminate locals. -/
structure Control (σ V : Type) where
  eval : Expr → σ → Option (V × σ)
  truth : V → Option Bool
  equal : V → V → Option Bool
  declare : Binding → Option V → σ → Option σ
  enter : σ → Option σ
  leave : σ → Option σ

namespace Control
variable {σ V : Type} (c : Control σ V)

abbrev Action (σ α : Type) := StateT σ Option α
abbrev Step (σ V : Type) := Stmt → Action σ (Flow V)

def check {α : Type} (x : Option α) : Action σ α := fun s => x.map (·,s)

def update (f : σ → Option σ) : Action σ Unit := fun s => (f s).map ((),·)

def read (e : Expr) : Action σ V := c.eval e

def withScope (body : Action σ (Flow V)) : Action σ (Flow V) := do
  update c.enter
  let flow ← body
  update c.leave
  return flow

def sequence (step : Step σ V) : List Stmt → Action σ (Flow V)
  | [] => pure .normal
  | x :: xs => do
    let flow ← step x
    match flow with
    | .normal => sequence step xs
    | _ => return flow

def bindLocal (v : Binding) : Action σ Unit :=
  match v.init with
  | none => update (c.declare v none)
  | some e => do update (c.declare v (some (← c.read e)))

def locals : List Binding → Action σ (Flow V)
  | [] => pure .normal
  | v :: vs => do
    c.bindLocal v
    locals vs

def test (e : Expr) : Action σ Bool := do check (c.truth (← c.read e))

/-- A do loop bypasses just the first test. A continue in a for loop
still evaluates the increment before testing again. -/
def loop (step : Step σ V) (body : Stmt) (cond : Expr) (inc : Option Expr) :
    Nat → Bool → Action σ (Flow V)
  | 0, _ => check none
  | n+1, first => do
    let go ← if first then pure true else c.test cond
    if !go then return .normal
    let flow ← step body
    match flow with
    | .ret _ => return flow
    | .stop => return .normal
    | .normal | .next =>
      if let some e := inc then
        let _ ← c.read e
      loop step body cond inc n false

/-- Clang nests consecutive case labels around the first statement.
The other statements in that arm are siblings in the enclosing block. -/
def labels : Stmt → List Expr × Bool × Stmt
  | .label x first =>
    let (xs,fallback,body) := labels first
    (x::xs,fallback,body)
  | .fallback first =>
    let (xs,_,body) := labels first
    (xs,true,body)
  | body => ([],false,body)

def matchesKey (key : V) : List Expr → Action σ Bool
  | [] => pure false
  | e::es => do
    if ← check (c.equal key (← c.read e)) then return true
    matchesKey key es

/-- Search for a match before taking the default. The release coverage
check restricts all case expressions to integer and enum constants. -/
def select (key : V) : List Stmt → List Stmt → Action σ (List Stmt)
  | [], fallback => pure fallback
  | x::xs, fallback => do
    let (keys,defaulted,_) := labels x
    if ← c.matchesKey key keys then return x::xs
    select key xs (if defaulted then x::xs else fallback)

def dispatch (step : Step σ V) (key : V) (xs : List Stmt) : Action σ (Flow V) := do
  let rest ← c.select key xs []
  let flow ← sequence step (rest.map fun x => (labels x).2.2)
  match flow with
  | .stop => return .normal
  | _ => return flow

/-- Fuel bounds statement depth and each loop's tests. Exhaustion,
unsupported shapes and failed operations all produce outer none.
An ordinary C rejection is a successful return carrying its value. -/
def run : Nat → Step σ V
  | 0 => fun _ => check none
  | n+1 => fun stmt =>
    let step := run n
    match stmt with
    | .absent | .comment _ | .localEnum .. => pure .normal
    | .stop => pure .stop
    | .next => pure .next
    | .exit => pure (.ret none)
    | .ret e => do return .ret (some (← c.read e))
    | .eval e => do
      let _ ← c.read e
      return .normal
    | .declare vs => c.locals vs
    | .block xs => c.withScope (sequence step xs)
    | .branch cond yes no => c.withScope (do
      let go ← c.test cond
      step (if go then yes else no))
    | .forLoop start cond inc body => c.withScope (do
      let .normal ← step start | check none
      c.loop step body cond (some inc) (n+1) false)
    | .whileLoop cond body => c.withScope (c.loop step body cond none (n+1) false)
    | .doLoop body cond => c.withScope (c.loop step body cond none (n+1) true)
    | .switch key (.block xs) => c.withScope (do
      let v ← c.read key
      c.withScope (c.dispatch step v xs))
    | .switch .. | .label .. | .fallback .. | .debug _ => check none

theorem eval_failure (fuel : Nat) (e : Expr) (s : σ) (fault : c.eval e s = none) :
    c.run fuel (.eval e) s = none := by
  cases fuel <;> simp [run,check,bind,StateT.bind,read,fault]

/-- Earlier declarators may have changed the state. Failure in the
current initializer aborts the declaration even if the value is unused. -/
theorem initializer_failure (n : Nat) (before after : List Binding) (v : Binding)
    (s t : σ) (e : Expr) (earlier : c.run (n+1) (.declare before) s = some (.normal,t))
    (init : v.init = some e) (fault : c.eval e t = none) :
    c.run (n+1) (.declare (before ++ v::after)) s = none := by
  simp only [run] at earlier ⊢
  induction before generalizing s with
  | nil =>
    cases earlier
    simp [locals,bindLocal,init,bind,StateT.bind,read,fault]
  | cons b bs ih =>
    simp only [List.cons_append,locals,bind,StateT.bind,Option.bind_eq_some_iff] at earlier ⊢
    obtain ⟨⟨_,u⟩,got,rest⟩ := earlier
    simp [got,ih _ rest]

theorem block_failure (n : Nat) (x : Stmt) (xs : List Stmt) (s t : σ)
    (opened : c.enter s = some t) (fault : c.run n x t = none) :
    c.run (n+1) (.block (x::xs)) s = none := by
  simp [run,withScope,opened,sequence,fault,bind,StateT.bind,update]

end Control
end RegScript.CSource.Fault

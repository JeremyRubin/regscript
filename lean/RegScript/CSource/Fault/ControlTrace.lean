import RegScript.CSource.Fault.Control

namespace RegScript.CSource.Fault.Control
open RestrictedC.Verifier (Stmt Expr Binding)

structure Event (σ V : Type) where
  expr : Expr
  before : σ
  value : V
  after : σ

variable {σ V α β : Type} (c : Control σ V)

private def keep (f : σ → Option σ) (s : σ × List (Event σ V)) :=
  (f s.1).map (·,s.2)

/-- Retain every successful evaluation in reverse order. Entering or
leaving a scope changes only the underlying machine state. -/
def traced : Control (σ × List (Event σ V)) V where
  eval e state := do
    let (v,t) ← c.eval e state.1
    return (v,t,⟨e,state.1,v,t⟩ :: state.2)
  truth := c.truth
  equal := c.equal
  enter := keep c.enter
  leave := keep c.leave
  declare b v := keep (c.declare b v)

/-- Replaying a successful action preserves any earlier trace and adds
only events justified by the expression model. -/
private def Sim (f : Action σ α) (g : Action (σ × List (Event σ V)) α) : Prop :=
  ∀ s a t, f s = some (a,t) → ∃ events : List (Event σ V),
    (∀ x ∈ events, c.eval x.expr x.before = some (x.value,x.after)) ∧
    ∀ prior, g (s,prior) = some (a,t,events ++ prior)

private theorem Sim.of_pure (a : α) : c.Sim (pure a) (pure a) := by
  intro s x t h
  cases h
  exact ⟨[],by simp,fun _ => rfl⟩

private theorem Sim.of_check (x : Option α) : c.Sim (check x) (check x) := by
  intro s a t h
  cases x <;> cases h
  exact ⟨[],by simp,fun _ => rfl⟩

private theorem Sim.of_update (f : σ → Option σ) : c.Sim (update f) (update (keep f)) := by
  intro s a t h
  cases ok : f s <;> simp [update,ok] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨[],by simp,fun _ => by simp [update,keep,ok]⟩

private theorem Sim.of_read (e : Expr) : c.Sim (c.read e) (c.traced.read e) := by
  intro s v t h
  change c.eval e s = _ at h
  exact ⟨[⟨e,s,v,t⟩],by simpa using h,fun _ => by simp [read,traced,h]⟩

private theorem Sim.of_bind {f : Action σ α} {g : Action (σ × List (Event σ V)) α}
    {k : α → Action σ β} {l : α → Action (σ × List (Event σ V)) β}
    (first : c.Sim f g) (rest : ∀ x, c.Sim (k x) (l x)) : c.Sim (f >>= k) (g >>= l) := by
  intro s b t h
  simp only [bind,StateT.bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,u⟩,one,two⟩ := h
  obtain ⟨xs,ok,ran⟩ := first _ _ _ one
  obtain ⟨ys,good,more⟩ := rest a _ _ _ two
  exact ⟨ys ++ xs,List.forall_mem_append.mpr ⟨good,ok⟩,
    fun _ => by simp [bind,StateT.bind,ran,more]⟩

private theorem Sim.of_scope {f : Action σ (Flow V)} {g : Action (σ × List (Event σ V)) (Flow V)}
    (body : c.Sim f g) : c.Sim (c.withScope f) (c.traced.withScope g) := by
  unfold withScope
  exact Sim.of_bind c (Sim.of_update c _) fun _ => Sim.of_bind c body fun _ =>
    Sim.of_bind c (Sim.of_update c _) fun _ => Sim.of_pure c _

private theorem Sim.of_locals (vs : List Binding) : c.Sim (c.locals vs) (c.traced.locals vs) := by
  induction vs with
  | nil => exact Sim.of_pure c _
  | cons v vs ih =>
    rw [locals,locals]
    apply Sim.of_bind c _ (fun _ => ih)
    unfold bindLocal
    cases v.init with
    | none => exact Sim.of_update c _
    | some e => exact Sim.of_bind c (Sim.of_read c e) fun _ => Sim.of_update c _

private theorem Sim.of_test (e : Expr) : c.Sim (c.test e) (c.traced.test e) :=
  Sim.of_bind c (Sim.of_read c e) fun _ => Sim.of_check c _

private theorem Sim.of_matchesKey (key : V) (es : List Expr) :
    c.Sim (c.matchesKey key es) (c.traced.matchesKey key es) := by
  induction es with
  | nil => exact Sim.of_pure c _
  | cons e es ih =>
    rw [matchesKey,matchesKey]
    apply Sim.of_bind c (Sim.of_read c e)
    intro v
    apply Sim.of_bind c (Sim.of_check c _)
    intro matched
    cases matched
    · exact ih
    · exact Sim.of_pure c _

private theorem Sim.of_select (key : V) (xs fallback : List Stmt) :
    c.Sim (c.select key xs fallback) (c.traced.select key xs fallback) := by
  induction xs generalizing fallback with
  | nil => exact Sim.of_pure c _
  | cons x xs ih =>
    rw [select,select]
    obtain ⟨keys,defaulted,stmt⟩ := labels x
    apply Sim.of_bind c (Sim.of_matchesKey c _ _)
    intro hit
    cases hit
    · exact ih _
    · exact Sim.of_pure c _

variable {f : Step σ V} {g : Step (σ × List (Event σ V)) V}

private theorem Sim.of_sequence (step : ∀ x, c.Sim (f x) (g x)) (xs : List Stmt) :
    c.Sim (sequence f xs) (sequence g xs) := by
  induction xs with
  | nil => exact Sim.of_pure c _
  | cons x xs ih =>
    rw [sequence,sequence]
    apply Sim.of_bind c (step x)
    intro flow
    cases flow <;> first | exact ih | exact Sim.of_pure c _

private theorem Sim.of_dispatch (step : ∀ x, c.Sim (f x) (g x)) (key : V) (xs : List Stmt) :
    c.Sim (c.dispatch f key xs) (c.traced.dispatch g key xs) := by
  unfold dispatch
  apply Sim.of_bind c (Sim.of_select c _ _ _)
  intro rest
  apply Sim.of_bind c (Sim.of_sequence c step _)
  intro flow
  cases flow <;> exact Sim.of_pure c _

private theorem Sim.of_loop (step : ∀ x, c.Sim (f x) (g x)) (body : Stmt) (cond : Expr)
    (inc : Option Expr) (n : Nat) (first : Bool) :
    c.Sim (c.loop f body cond inc n first) (c.traced.loop g body cond inc n first) := by
  induction n generalizing first with
  | zero => exact Sim.of_check c _
  | succ n ih =>
    rw [loop,loop]
    cases first <;> first | apply Sim.of_bind c (Sim.of_test c _) | apply Sim.of_bind c (Sim.of_pure c _)
    all_goals
      intro go
      cases go
      · exact Sim.of_pure c _
      apply Sim.of_bind c (step body)
      intro flow
      cases flow <;> try exact Sim.of_pure c _
      all_goals
        cases inc with
        | none => exact ih _
        | some e => exact Sim.of_bind c (Sim.of_read c e) fun _ => ih _

private theorem Sim.of_run (n : Nat) (stmt : Stmt) : c.Sim (c.run n stmt) (c.traced.run n stmt) := by
  induction n generalizing stmt with
  | zero => exact Sim.of_check c _
  | succ n ih =>
    rw [run,run]
    cases stmt <;> first | exact Sim.of_pure c _ | exact Sim.of_check c _ | skip
    case ret | eval => exact Sim.of_bind c (Sim.of_read c _) fun _ => Sim.of_pure c _
    case declare => exact Sim.of_locals c _
    case block => exact Sim.of_scope c (Sim.of_sequence c ih _)
    case branch => exact Sim.of_scope c (Sim.of_bind c (Sim.of_test c _) fun _ => ih _)
    case forLoop =>
      apply Sim.of_scope c
      apply Sim.of_bind c (ih _)
      intro flow
      cases flow <;> first | exact Sim.of_loop c ih _ _ _ _ _ | exact Sim.of_check c _
    case doLoop | whileLoop => exact Sim.of_scope c (Sim.of_loop c ih _ _ _ _ _)
    case switch e body =>
      cases body <;> try exact Sim.of_check c _
      exact Sim.of_scope c (Sim.of_bind c (Sim.of_read c e) fun _ => Sim.of_scope c (Sim.of_dispatch c ih _ _))

/-- Transfer any expression safety certificate to every event in an
actual replay, including tests, loop increments and initializers. -/
theorem trace_run (P : Expr → σ → V → σ → Prop)
    (cert : ∀ e s v t, c.eval e s = some (v,t) → P e s v t)
    {n stmt s flow t} (ok : c.run n stmt s = some (flow,t)) :
    ∃ events, c.traced.run n stmt (s,[]) = some (flow,t,events) ∧
      ∀ x ∈ events, P x.expr x.before x.value x.after := by
  obtain ⟨events,valid,replay⟩ := Sim.of_run c n stmt _ _ _ ok
  exact ⟨events,by simpa using replay [],fun x hx => cert _ _ _ _ (valid x hx)⟩

end RegScript.CSource.Fault.Control

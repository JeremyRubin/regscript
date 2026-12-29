import RegScript.Nano.Symbolic.Control

namespace RegScript.NanoBase.Symbolic.Calls
open Std.Tactic.BVDecide ReleaseControl ShaMessage

/-- Cursor positions and bank indices are fixed along a path. Bank payload
bytes and the predicates controlling the path can depend on the witness. -/
structure Services (σ : Type) where
  debit : Nat → σ → Paths σ
  dispatch : σ → σ
  move : Nat → Nat → σ → Option (Nat × σ)
  peek : Nat → Nat → σ → Option Value
  write : Nat → Value → σ → Paths σ
  restore : Nat → σ → σ → σ

def argument (c : Services σ) (banks : Bytes) (s : σ) :
    ReleaseBatch.Arg → Option (Value × σ)
  | .literal data => some (data.map literal,s)
  | .fromBank sel n => do
    let id ← banks[(sel-1)/2]?
    let (age,t) ← c.move sel n s
    return (← c.peek id.toNat age t, t)

def load (c : Services σ) (banks : Bytes) (dst : Nat) (s : σ) (arg : ReleaseBatch.Arg) :
    Paths σ :=
  match argument c banks s arg with
  | none => .reject
  | some (v,t) => do c.write dst v (← c.debit (1+(v.length+7)/8) t)

def loadArgs (c : Services σ) (banks : Bytes) : List ReleaseBatch.Arg → Nat → σ → Paths σ
  | [], _, s => .done s
  | arg::rest, dst, s => do loadArgs c banks rest (dst+1) (← load c banks dst s arg)

def direct (c : Services σ) (call : Nat → σ → Paths σ) (s : σ) (d : Direct) : Paths σ := do
  let loaded ← loadArgs c d.banks d.target.arguments 0 s
  let result ← call d.target.id loaded
  return match d.restore with
  | none => result
  | some mask => c.restore mask s result

def visit (c : Services σ) (call : Nat → σ → Paths σ) (banks : Bytes) :
    List ReleaseBatch.Call → σ → Paths σ
  | [], s => .done s
  | record::rest, s => do
    let charged ← c.debit 1 s
    let loaded ← loadArgs c banks record.arguments 0 (c.dispatch charged)
    let result ← call record.id loaded
    visit c call banks rest result

structure Correct (env : BVExpr.Assignment) (R : σ → τ → Prop)
    (c : Services σ) (e : Effects τ) : Prop where
  debit : ∀ k s t, R s t → Option.Rel R ((c.debit k s).eval env) (e.debit k t)
  dispatch : ∀ s t, R s t → R (c.dispatch s) (e.dispatch t)
  move : ∀ sel n s t, R s t →
    Option.Rel (fun x y => x.1 = y.1 ∧ R x.2 y.2) (c.move sel n s) (e.move sel n t)
  peek : ∀ id age s t, R s t → (c.peek id age s).map (readValue env) = e.peek id age t
  write : ∀ dst v s t, R s t →
    Option.Rel R ((c.write dst v s).eval env) (e.write dst (readValue env v) t)
  restore : ∀ mask s t x y, R s t → R x y → R (c.restore mask s x) (e.restore mask t y)

variable {env : BVExpr.Assignment} {R : σ → τ → Prop} {c : Services σ} {e : Effects τ}
  {call : Control.Call σ} {invoke : Invoke τ}

theorem load_correct (ok : Correct env R c e) (invoke : Invoke τ) (os : List Nat)
    (depth : Nat) (banks : Bytes) (dst : Nat) (s : σ) (t : τ) (h : R s t)
    (arg : ReleaseBatch.Arg) :
    Option.Rel R ((load c banks dst s arg).eval env)
      (ReleaseBatch.load (callEffects e invoke os depth) banks dst t arg) := by
  have store (v : Value) (x : σ) (y : τ) (rel : R x y) :
      Option.Rel R ((do c.write dst v (← c.debit (1+(v.length+7)/8) x) : Paths σ).eval env)
        ((e.debit (1+((readValue env v).length+7)/8) y).bind
          (e.write dst (readValue env v))) := by
    rw [show (readValue env v).length = v.length from List.length_map _]
    exact Paths.bind_rel (ok.debit _ _ _ rel) (ok.write dst v)
  unfold load ReleaseBatch.load argument callEffects
  cases arg with
  | literal data =>
    have r := store (data.map literal) s t h
    have eq : readValue env (data.map literal) = data := by
      simp [readValue,List.map_map,show byte env ∘ literal = id from rfl]
    rw [eq] at r
    exact r
  | fromBank sel n =>
    dsimp only [bind]
    cases banks[(sel-1)/2]? with
    | none => exact .none
    | some id =>
      simp only [Option.bind_some]
      have moved := ok.move sel n s t h
      generalize c.move sel n s = m at moved ⊢
      generalize e.move sel n t = k at moved ⊢
      cases moved with
      | none => exact .none
      | some hmove =>
        rename_i x y
        obtain ⟨a,u⟩ := x
        obtain ⟨b,v⟩ := y
        obtain ⟨eq,rel⟩ := hmove
        change a = b at eq
        subst b
        simp only [Option.bind_some]
        rw [← ok.peek id.toNat a u v rel]
        cases c.peek id.toNat a u with
        | none => exact .none
        | some data => exact store data u v rel

theorem args_correct (ok : Correct env R c e) (invoke : Invoke τ) (os : List Nat)
    (depth : Nat) (banks : Bytes) (args : List ReleaseBatch.Arg) (dst : Nat)
    (s : σ) (t : τ) (h : R s t) :
    Option.Rel R ((loadArgs c banks args dst s).eval env)
      (ReleaseBatch.loadArgs (callEffects e invoke os depth) banks args dst t) := by
  induction args generalizing dst s t with
  | nil => exact .some h
  | cons arg rest ih =>
    rw [loadArgs,ReleaseBatch.loadArgs]
    exact Paths.bind_rel (load_correct ok invoke os depth banks dst s t h arg) (ih (dst+1))

theorem direct_correct (ok : Correct env R c e) (calls : Control.Calls env R call invoke)
    (os : List Nat) (depth : Nat) (s : σ) (t : τ) (h : R s t) (d : Direct) :
    Option.Rel R ((direct c (call os depth) s d).eval env)
      (runDirect e invoke os depth t d) := by
  unfold direct runDirect
  apply Paths.bind_rel (args_correct ok invoke os depth _ _ _ _ _ h)
  intro x y input
  apply Paths.bind_rel (calls os depth _ _ _ input)
  intro u v result
  cases d.restore with
  | none => exact .some result
  | some mask => exact .some (ok.restore mask s t u v h result)

theorem visit_correct (ok : Correct env R c e) (calls : Control.Calls env R call invoke)
    (os : List Nat) (depth : Nat) (banks : Bytes) (records : List ReleaseBatch.Call)
    (s : σ) (t : τ) (h : R s t) :
    Option.Rel R ((visit c (call os depth) banks records s).eval env)
      (ReleaseBatch.visit (callEffects e invoke os depth) banks records t) := by
  induction records generalizing s t with
  | nil => exact .some h
  | cons record rest ih =>
    rw [visit,ReleaseBatch.visit]
    simp only [ReleaseBatch.invoke,bind,Option.bind_assoc]
    apply Paths.bind_rel (ok.debit 1 s t h)
    intro x y charged
    apply Paths.bind_rel (args_correct ok invoke os depth banks record.arguments 0 _ _
      (ok.dispatch x y charged))
    intro u v loaded
    exact Paths.bind_rel (calls os depth record.id u v loaded) ih

abbrev Ordinary (σ : Type) := List Nat → Nat → UInt8 → Bytes → σ → Paths σ
abbrev Bank (σ : Type) := List Nat → Nat → Nat → Nat → Option BankAge → σ → Paths σ

def atom (c : Services σ) (bank : Bank σ) (ordinary : Ordinary σ) (call : Control.Call σ)
    (os : List Nat) (depth offset : Nat) (s : σ) : Atom → Paths σ
  | .ordinary header args => ordinary os offset header args s
  | .bank dst kind id age => bank os dst kind id age s
  | .call d => direct c (call os depth) s d
  | .batch b => visit c (call os depth) b.banks b.records s

theorem atoms_correct (ok : Correct env R c e) (bank : Bank σ) (ordinary : Ordinary σ)
    (banks : ∀ os dst kind id age x y, R x y →
      Option.Rel R ((bank os dst kind id age x).eval env) (e.bank os dst kind id age y))
    (ops : ∀ os offset head args x y, R x y →
      Option.Rel R ((ordinary os offset head args x).eval env) (e.ordinary os offset head args y)) :
    Control.Atoms env R (atom c bank ordinary) e := by
  intro call invoke calls os depth offset x y op h
  cases op with
  | ordinary head args => exact ops os offset head args x y h
  | bank dst kind id age => exact banks os dst kind id age x y h
  | call d => exact direct_correct ok calls os depth x y h d
  | batch b => exact visit_correct ok calls os depth b.banks b.records x y h

/-- Main and routines resolve instruction positions relative to their
own stored spans. All other effects are shared. -/
def compiler (d : Directory) (c : Services σ)
    (source : List Nat → UInt8 → σ → Paths (Value × σ))
    (bank : Bank σ) (ordinary : Ordinary σ) (join : Control.Join σ) : Control.Compiler σ where
  join := join
  debit := c.debit
  dispatch := c.dispatch
  source := source
  atom := atom c bank (fun os pc => ordinary os (d.starts.1 + pc))
  routine := fun id => atom c bank (fun os pc => ordinary os (d.starts.2[id]?.getD 0 + pc))

theorem compiler_correct (d : Directory) (ok : Correct env R c e)
    (source : List Nat → UInt8 → σ → Paths (Value × σ)) (bank : Bank σ) (ordinary : Ordinary σ)
    (reads : ∀ os sel s t, R s t →
      Option.Rel (fun a b => readValue env a.1 = b.1 ∧ R a.2 b.2)
        ((source os sel s).eval env) (e.source os sel t))
    (banks : ∀ os dst kind id age x y, R x y →
      Option.Rel R ((bank os dst kind id age x).eval env) (e.bank os dst kind id age y))
    (ops : ∀ os offset head args x y, R x y →
      Option.Rel R ((ordinary os offset head args x).eval env) (e.ordinary os offset head args y))
    {join : Control.Join σ} (joins : Control.Joins env R join) :
    Control.Correct env R (compiler d c source bank ordinary join) (e.located d) := by
  have located : Correct env R c (e.located d) :=
    ⟨ok.debit,ok.dispatch,ok.move,ok.peek,ok.write,ok.restore⟩
  refine ⟨joins,ok.debit,ok.dispatch,reads,?_,?_⟩
  · exact atoms_correct located bank (fun os pc => ordinary os (d.starts.1+pc)) banks
      (fun os pc => ops os (d.starts.1+pc))
  · intro id
    have routine : Correct env R c ((e.located d).callee id) :=
      ⟨ok.debit,ok.dispatch,ok.move,ok.peek,ok.write,ok.restore⟩
    exact atoms_correct routine bank (fun os pc => ordinary os (d.starts.2[id]?.getD 0+pc))
      banks (fun os pc => ops os (d.starts.2[id]?.getD 0+pc))

end RegScript.NanoBase.Symbolic.Calls

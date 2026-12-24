import RegScript.ReleaseBatch

namespace RegScript.Projection

def pair (view : σ → τ) (p : α × σ) : α × τ := (p.1,view p.2)

theorem bindMap (v : α → β) (w : γ → δ) {x : Option α} {y : Option β} {f : α → Option γ}
    {g : β → Option δ} (pre : x.map v = y) (rest : ∀ a, (f a).map w = g (v a)) :
    (x.bind f).map w = y.bind g := by
  rw [←pre]
  cases x with
  | none => rfl
  | some a => exact rest a

theorem fold (view : σ → τ) (f : σ → α → Option σ) (g : τ → α → Option τ)
    (step : ∀ s i,(f s i).map view = g (view s) i) (is : List α) (s : σ) :
    (is.foldlM f s).map view = is.foldlM g (view s) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact bindMap _ _ (step s i) ih

end RegScript.Projection

namespace RegScript.ReleaseBatch
open Projection

structure Projection (view : σ → τ) (e : Effects σ) (f : Effects τ) : Prop where
  debit : ∀ n s,(e.debit n s).map view = f.debit n (view s)
  move : ∀ selector n s,(e.move selector n s).map (pair view) = f.move selector n (view s)
  peek : ∀ id age s,e.peek id age s = f.peek id age (view s)
  write : ∀ dst v s,(e.write dst v s).map view = f.write dst v (view s)
  dispatch : ∀ s,view (e.dispatch s) = f.dispatch (view s)
  call : ∀ id s,(e.call id s).map view = f.call id (view s)

variable {view : σ → τ} {e : Effects σ} {f : Effects τ} (rel : Projection view e f)
include rel

private theorem project_load (banks : Bytes) (dest : Nat) (s : σ) (a : Arg) :
    (load e banks dest s a).map view = load f banks dest (view s) a := by
  cases a with
  | literal v => exact bindMap view _ (rel.debit _ s) (rel.write dest v)
  | fromBank selector n =>
    simp only [load]
    cases banks[(selector-1)/2]? with
    | none => rfl
    | some id =>
      simp only [bind,Option.bind_some]
      apply bindMap (pair view) _ (rel.move _ _ _)
      rintro ⟨age,st⟩
      simp only [pair,rel.peek]
      cases f.peek id.toNat age (view st) with
      | none => rfl
      | some v => exact bindMap view _ (rel.debit _ st) (rel.write dest v)

theorem project_args (banks : Bytes) (args : List Arg) (dest : Nat) (s : σ) :
    (loadArgs e banks args dest s).map view = loadArgs f banks args dest (view s) := by
  induction args generalizing dest s with
  | nil => rfl
  | cons a args ih => exact bindMap view _ (project_load rel banks dest s a) (ih (dest+1))

private theorem project_record (banks : Bytes) (call : Call) (s : σ) :
    (invoke e banks call s).map view = invoke f banks call (view s) := by
  unfold invoke
  apply bindMap view _ (rel.debit _ _)
  intro paid
  rw [← rel.dispatch]
  exact bindMap view _ (project_args rel banks call.arguments 0 (e.dispatch paid)) (rel.call _)

theorem project_execute (b : Batch) (s : σ) : (execute e b s).map view = execute f b (view s) := by
  unfold execute
  induction b.records generalizing s with
  | nil => rfl
  | cons c calls ih => exact bindMap view _ (project_record rel b.banks c s) ih

end RegScript.ReleaseBatch

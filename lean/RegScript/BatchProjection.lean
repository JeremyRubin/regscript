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
  peek : ∀ id age s,e.peek id age s = f.peek id age (view s)
  write : ∀ dst v s,(e.write dst v s).map view = f.write dst v (view s)
  dispatch : ∀ s,view (e.dispatch s) = f.dispatch (view s)
  call : ∀ id ord s,(e.call id ord s).map view = f.call id ord (view s)

variable {view : σ → τ} {e : Effects σ} {f : Effects τ} (rel : Projection view e f)
include rel

private theorem project_load (banks : Bytes) (dest : Nat) (ages : List Nat) (s : σ) (a : Arg) :
    (load e banks dest ages s a).map (pair view) = load f banks dest ages (view s) a := by
  have save (v : Bytes) (cs : List Nat) :
      ((e.debit (1 + (v.length+7)/8) s).bind (fun paid =>
        (e.write dest v paid).map (cs,·))).map (pair view) =
        (f.debit (1 + (v.length+7)/8) (view s)).bind (fun paid => (f.write dest v paid).map (cs,·)) := by
    apply bindMap view _ (rel.debit _ _)
    intro paid
    rw [← rel.write dest v paid]
    cases e.write dest v paid <;> rfl
  cases a with
  | literal v => simpa [load,Option.map_eq_bind,Function.comp_def,bind,pure] using save v ages
  | fromBank slot n =>
    simp only [load,rel.peek]
    cases h : banks[slot]? with
    | none => rfl
    | some id =>
      cases h' : ages[slot]? with
      | none => rfl
      | some old =>
        by_cases ok : 0 ≤ nextAge old n
        · simp only [bind,Option.bind_some,guard,ok,if_true,pure]
          cases f.peek id.toNat (nextAge old n).toNat (view s) with
          | none => rfl
          | some v => simpa [Option.map_eq_bind,Function.comp_def,bind,pure] using save v (ages.set slot (nextAge old n).toNat)
        · simp [guard,ok,failure,bind]

private theorem project_args (banks : Bytes) (args : List Arg) (dest : Nat) (ages : List Nat) (s : σ) :
    (loadArgs e banks args dest ages s).map (pair view) = loadArgs f banks args dest ages (view s) := by
  induction args generalizing dest ages s with
  | nil => rfl
  | cons a args ih =>
    exact bindMap (pair view) _ (project_load rel banks dest ages s a)
      (fun (cs,st) => ih (dest+1) cs st)

private theorem project_record (banks : Bytes) (ord : Nat) (call : Call) (ages : List Nat) (s : σ) :
    (invoke e banks ord call ages s).map (pair view) = invoke f banks ord call ages (view s) := by
  unfold invoke
  apply bindMap view _ (rel.debit _ _)
  intro paid
  rw [← rel.dispatch]
  exact bindMap (pair view) _ (project_args rel banks call.arguments 0 ages (e.dispatch paid)) (fun (cs,st) =>
    bindMap view _ (rel.call _ _ st) (fun _ => rfl))

private theorem project_visit (banks : Bytes) (ord : Nat) (calls : List Call) (ages : List Nat) (s : σ) :
    (visit e banks ord calls ages s).map view = visit f banks ord calls ages (view s) := by
  induction calls generalizing ages s with
  | nil => rfl
  | cons c calls ih =>
    exact bindMap (pair view) _ (project_record rel banks ord c ages s)
      (fun (cs,st) => ih cs st)

theorem project_execute (b : Batch) (s : σ) : (execute e b s).map view = execute f b (view s) := by
  unfold execute
  apply bindMap view _ (rel.debit _ _)
  intro paid
  apply fold
  intro st ord
  exact bindMap view _ (rel.debit _ st) (project_visit rel b.banks ord b.records _)

end RegScript.ReleaseBatch

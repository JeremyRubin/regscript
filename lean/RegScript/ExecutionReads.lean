import RegScript.ReleaseControl

/-! The VM issues a sequence of field reads. The reader may reject or
advance a page frontier, but cannot steer execution. The sequence only
appears in the proof. The executable checks each read as it occurs. -/
namespace RegScript.ExecutionReads

abbrev Reader := Nat → Nat → Nat → Option Nat
abbrev Run (α : Type) := ReaderT Reader (StateT Nat Option) α

def read (start size : Nat) : Run Unit := fun watch frontier =>
  (watch frontier start size).map fun next => ((), next)

def original (x : Option α) : Run α := fun _ f => x.map (·, f)

abbrev Fields := List (Nat × Nat)

def replayFields (watch : Reader) (frontier : Nat) (fields : Fields) : Option Nat :=
  fields.foldlM (fun f ⟨pos,len⟩ => watch f pos len) frontier

/-- One trace works for every reader, including readers that stop
early. If the plain execution fails, the checked result is always
failure and the choice of trace is immaterial. -/
def Projects (tracked : Run α) (plain : Option α) : Prop :=
  ∃ fields : Fields, ∀ watch f, tracked watch f =
    plain.bind fun a => (replayFields watch f fields).map (a, ·)

theorem Projects.step (pos len : Nat) : Projects (read pos len) (some ()) := by
  refine ⟨[(pos,len)], fun watch f => ?_⟩
  simp [read, replayFields]

theorem Projects.lift (x : Option α) : Projects (original x) x := by
  refine ⟨[], fun _ _ => ?_⟩
  cases x <;> rfl

theorem Projects.ret (v : α) : Projects (pure v) (some v) := ⟨[], fun _ _ => rfl⟩

theorem Projects.bind {t : Run α} {x : Option α} {u : α → Run β} {y : α → Option β}
    (first : Projects t x) (more : ∀ a, x = some a → Projects (u a) (y a)) :
    Projects (t >>= u) (x >>= y) := by
  obtain ⟨xs, first⟩ := first
  cases x with
  | none =>
    refine ⟨[], fun w f => ?_⟩
    change ((t w f).bind fun a => u a.1 w a.2) = none
    rw [first]
    rfl
  | some a =>
    obtain ⟨ys, next⟩ := more a rfl
    refine ⟨xs ++ ys, fun w f => ?_⟩
    have append : replayFields w f (xs ++ ys) =
        (replayFields w f xs).bind (fun g => replayFields w g ys) := by
      simp only [replayFields, List.foldlM_append, Option.bind_eq_bind]
    change ((t w f).bind fun r => u r.1 w r.2) =
      (y a).bind fun b => (replayFields w f (xs ++ ys)).map (b, ·)
    rw [first, append]
    cases replayFields w f xs with
    | none => cases y a <;> rfl
    | some g => exact next w g

theorem Projects.fold {step : σ → α → Run σ} {plain : σ → α → Option σ}
    (ok : ∀ s a, Projects (step s a) (plain s a)) (xs : List α) (init : σ) :
    Projects (xs.foldlM step init) (xs.foldlM plain init) := by
  induction xs generalizing init with
  | nil => exact .ret _
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (ok _ _).bind (fun _ _ => ih _)

theorem Projects.accept {t : Run α} {x : Option α} (ok : Projects t x)
    {w : Reader} {f g : Nat} {a : α} (h : t w f = some (a,g)) : x = some a := by
  obtain ⟨fields, eq⟩ := ok
  rw [eq] at h
  obtain ⟨a, rfl, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  rfl

theorem Projects.erase {t : Run α} {x : Option α} (ok : Projects t x) (f : Nat) :
    (t (fun cursor _ _ => some cursor) f).map Prod.fst = x := by
  obtain ⟨fields, eq⟩ := ok
  have unchanged : replayFields (fun cursor _ _ => some cursor) f fields = some f := by
    clear eq
    unfold replayFields
    induction fields with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [eq, unchanged]
  cases x <;> rfl

end RegScript.ExecutionReads

import RegScript.ReleaseControl

/-! Instrument execution with a forward page frontier. A failing
read short-circuits the VM. With a total reader the projection back
to the original machine is exact, including failure. -/
namespace RegScript.ExecutionReads

abbrev Run (α : Type) := StateT Nat Option α
abbrev Reader := Nat → Nat → Nat → Option Nat

def read (watch : Reader) (start size : Nat) : Run Unit := fun frontier =>
  (watch frontier start size).map fun next => ((), next)

def original (x : Option α) : Run α := fun f => x.map (·, f)

/-- An instrumented step can reject an extra path only when the
reader can fail. It cannot introduce a value or change a result. -/
def Projects (mayFail : Prop) (tracked : Run α) (plain : Option α) : Prop :=
  ∀ f, (tracked f).map Prod.fst = plain ∨ mayFail ∧ tracked f = none

def Reads (mayFail : Prop) (watch : Reader) : Prop :=
  ∀ f pos len, watch f pos len = none → mayFail

variable {fail : Prop} {watch : Reader}

theorem Reads.step (ok : Reads fail watch) (pos len : Nat) :
    Projects fail (read watch pos len) (some ()) := by
  intro f
  unfold read
  cases h : watch f pos len with
  | none => exact .inr ⟨ok _ _ _ h,rfl⟩
  | some => exact .inl rfl

theorem Projects.lift (x : Option α) : Projects fail (original x) x := by
  intro f
  left
  cases x <;> rfl

theorem Projects.ret (v : α) : Projects fail (pure v) (some v) := fun _ => .inl rfl

theorem Projects.bind {t : Run α} {x : Option α} {u : α → Run β} {y : α → Option β}
    (first : Projects fail t x) (more : ∀ a, x = some a → Projects fail (u a) (y a)) :
    Projects fail (t >>= u) (x >>= y) := by
  intro f
  change ((t f).bind fun a => u a.1 a.2).map Prod.fst = x.bind y ∨
    fail ∧ ((t f).bind fun a => u a.1 a.2) = none
  rcases first f with eq | ⟨bad, h⟩
  · cases h : t f with
    | none =>
      rw [h] at eq
      rw [← eq]
      exact .inl rfl
    | some v =>
      obtain ⟨a,g⟩ := v
      rw [h] at eq
      have e : x = some a := eq.symm
      rw [e]
      exact more a e g
  · rw [h]
    exact .inr ⟨bad, rfl⟩

theorem Projects.fold {step : σ → α → Run σ} {plain : σ → α → Option σ}
    (ok : ∀ s a, Projects fail (step s a) (plain s a)) (xs : List α) (init : σ) :
    Projects fail (xs.foldlM step init) (xs.foldlM plain init) := by
  induction xs generalizing init with
  | nil => exact .ret _
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (ok _ _).bind (fun _ _ => ih _)

theorem Projects.accept {t : Run α} {x : Option α} (ok : Projects fail t x)
    {f g : Nat} {a : α} (h : t f = some (a,g)) : x = some a := by
  rcases ok f with eq | ⟨_,bad⟩
  · exact eq.symm.trans (by rw [h]; rfl)
  · rw [h] at bad; contradiction

theorem Projects.erase {t : Run α} {x : Option α} (ok : Projects False t x) (f : Nat) :
    (t f).map Prod.fst = x := (ok f).resolve_right fun h => h.1

end RegScript.ExecutionReads

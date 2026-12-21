import RegScript.CSource.Physical.Write

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

variable {ctx : Invocation}

/-- Reading a prefix can change the cursor, fees and bank counts.
The registers, bank bytes and slot addresses must survive. -/
def Preserves (run : Step (Machine ctx) α) : Prop :=
  ∀ m a t, run m = some (a,t) → t.cells = m.cells ∧ t.table.slots = m.table.slots

theorem Preserves.bind {f : Step (Machine ctx) α} {g : α → Step (Machine ctx) β}
    (before : Preserves f) (after : ∀ x, Preserves (g x)) : Preserves (f >>= g) := by
  intro m a t hit
  obtain ⟨⟨x,u⟩,first,second⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨cells,slots⟩ := before m x u first
  obtain ⟨cells',slots'⟩ := after x u a t second
  exact ⟨cells'.trans cells,slots'.trans slots⟩

theorem preserves_bind {f : ReleaseMachine.Op α} {g : α → ReleaseMachine.Op β}
    {a : Action ctx f} {k : ∀ x, Action ctx (g x)}
    (first : Preserves a.run) (next : ∀ x, Preserves (k x).run) :
    Preserves (bindAction a k).run :=
  Preserves.bind first next

theorem preserves_pure (v : α) : Preserves (pureAction (ctx := ctx) v).run := by
  intro m a t hit
  cases hit
  exact ⟨rfl,rfl⟩

theorem preserves_guard (p : Prop) [Decidable p] :
    Preserves (guardAction (ctx := ctx) p).run := by
  intro m a t hit
  by_cases h : p
  · simp only [guardAction,guard,h,if_true] at hit
    cases hit
    exact ⟨rfl,rfl⟩
  · simp [guardAction,guard,h,failure] at hit
    cases hit

theorem preserves_lift (v : Option α) : Preserves (liftAction (ctx := ctx) v).run := by
  intro m a t hit
  cases v <;> cases hit
  exact ⟨rfl,rfl⟩

theorem preserves_byte : Preserves (codeByte (ctx := ctx)).run := by
  intro m a t hit
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨rfl,rfl⟩

theorem preserves_debit (n : Nat) : Preserves (debit (ctx := ctx) n).run := by
  intro m a t hit
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨rfl,rfl⟩

theorem preserves_count (id : Nat) : Preserves (count (ctx := ctx) id).run := by
  intro m a t hit
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨rfl,rfl⟩

end RegScript.CSource.Physical

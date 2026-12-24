import RegScript.Nano.Storage.CursorState

namespace RegScript.NanoBase.CursorState
open TapeWalk TapeRefinement

/-- Live ordinals reside in REPEAT depth slots or an explicitly protected
caller slot. Calls and batch records pass the scope through unchanged. -/
def Scoped (p : Pins n m) (borrowed : Option (Layout 8 m)) (refs : Ordinals m) : Prop :=
  ∀ slot, .index slot∈refs → (∃ j,slot=p.loopIndex j) ∨ borrowed=some slot

theorem Scoped.nil (p : Pins n m) (borrowed : Option (Layout 8 m)) : Scoped p borrowed [] := by
  intro slot mem;cases mem

theorem Scoped.push (h : Scoped p borrowed refs) (j : Fin RoutineDepth.repeatLimit) :
    Scoped p borrowed (.index (p.loopIndex j)::refs) := by
  intro slot mem
  rcases List.mem_cons.mp mem with same|tail
  · cases same;exact .inl ⟨j,rfl⟩
  · exact h slot tail

theorem Scoped.pop (h : Scoped p borrowed (r::refs)) : Scoped p borrowed refs :=
  fun slot mem => h slot (List.mem_cons_of_mem r mem)

theorem Scoped.borrow {p : Pins n m} (h : Scoped p none refs) (slot : Layout 8 m) :
    Scoped p (some slot) (.index slot::refs) := by
  intro next mem
  rcases List.mem_cons.mp mem with same|tail
  · cases same;exact .inr rfl
  · rcases h next tail with loop|bad
    · exact .inl loop
    · contradiction

theorem Bindings.transfer {p : Pins n m} (h : Bindings p refs os f) (scope : Scoped p borrowed refs)
    (g : Frame m) (loops : ∀ j,(p.loopIndex j).get g=(p.loopIndex j).get f)
    (parent : ∀ slot,borrowed=some slot → slot.get g=slot.get f) : Bindings p refs os g := by
  induction h with
  | nil => constructor
  | @cons slot ord refs os f free next bound code tail ih =>
    have held : slot.get g=slot.get f := by
      rcases scope slot List.mem_cons_self with ⟨j,rfl⟩|outer
      · exact loops j
      · exact parent slot outer
    exact .cons free next bound (held.trans code) (ih scope.pop loops parent)

end RegScript.NanoBase.CursorState

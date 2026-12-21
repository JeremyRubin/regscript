import RegScript.CSource.Batch.Memory

namespace RegScript.CSource.BatchCursor
open DeclaredWorkspace (Workspace layout)

structure Request where
  bytes : Nat
  kind : DequeControl.Allocation

/-- Record the byte count and allocator selected by the C statements. -/
def request (arrays : Bool) (slots bankBytes : Nat) : Request :=
  ⟨layout.cursorWidth * slots + bankBytes,layout.allocate arrays⟩

/-- Independent rule for when an allocator failure is observable.
At exact capacity only a live array still needs separate storage. -/
def denied (w : Workspace) (arrays : Bool) (slots bankBytes : Nat) : Option Request :=
  let bytes := 4*slots + bankBytes
  let capacity := (w.residentSlots - 15) * w.cellWidth
  if (arrays || decide (bytes > capacity)) && (w.malloc bytes).isNone then
    some ⟨bytes,if arrays then .zero else .fresh⟩
  else none

theorem denied_eq (w : Workspace) (arrays : Bool) (slots bankBytes : Nat) :
    (if (reserve w arrays slots bankBytes).isNone then some (request arrays slots bankBytes)
     else none) = denied w arrays slots bankBytes := by
  simp only [reserve,request,denied,DeclaredWorkspace.allocate,layout,DequeControl.owns_eq,
    DequeControl.allocate_eq,DequeControl.dimensions.1,DequeControl.dimensions.2]
  cases arrays <;> cases w.malloc (4*slots + bankBytes) <;> simp
  split <;> simp

theorem reserve_slots {w : Workspace} {arrays : Bool} {slots bytes : Nat} {s : Storage}
    (ok : reserve w arrays slots bytes = some s) : s.slots = slots := by
  simp only [reserve] at ok
  split at ok
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl
  · cases ok
    rfl

/-- For comparison only, extend the allocator to a total one. A
successful reservation never uses any of the added replies. -/
def supplied (w : Workspace) : Workspace :=
  {w with malloc := fun n => some ((w.malloc n).getD (fun _ => 0))}

theorem supplied_available (w : Workspace) : (supplied w).available :=
  fun _ _ _ => ⟨_,rfl⟩

theorem reserve_supplied {w : Workspace} {arrays : Bool} {slots bytes : Nat} {s : Storage}
    (ok : reserve w arrays slots bytes = some s) :
    reserve (supplied w) arrays slots bytes = some s := by
  unfold supplied
  simp only [reserve,DeclaredWorkspace.allocate] at ok ⊢
  split at ok
  · rename_i separate
    simp only [separate,↓reduceIte]
    cases got : w.malloc (layout.cursorWidth*slots + bytes) with
    | none =>
      rw [got] at ok
      cases choice : layout.allocate arrays <;> rw [choice] at ok <;> cases ok
    | some arena => rw [got] at ok; exact ok
  · rename_i fits
    simp only [fits]
    exact ok

end RegScript.CSource.BatchCursor

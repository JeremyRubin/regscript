import RegScript.CSource.Batch.Memory

namespace RegScript.CSource.BatchCursor
open CellWrite (Pointer)
open DeclaredWorkspace (Workspace)

attribute [local irreducible] DequeControl.plan

/-- Block zero belongs to the workspace. Block one is local to this
invocation. A null argument is a no-op only when there is no local
allocation to discharge. Keep an invalid free distinct from free(NULL). -/
def release (s : Storage) : Option (Option Pointer) := do
  let owned := if s.origin.block = 0 then none else some s.origin
  let arg := DequeControl.plan.release.argument owned s.origin
  match arg with
  | none => guard (s.origin.block = 0)
  | some p => guard (p = s.origin ∧ p = ⟨1,0⟩)
  return arg

/-- The returned pointer is the base of the separate allocation,
never the bank suffix after the cursor prefix. At exact capacity
an ordinary bank uses free(NULL), while a live array still owns memory. -/
theorem release_eq {w : Workspace} {arrays : Bool} {slots bytes : Nat} {s : Storage}
    (ok : reserve w arrays slots bytes = some s) :
    release s = some (if arrays || decide (4 * slots + bytes > (w.residentSlots - 15) * w.cellWidth)
      then some ⟨1,0⟩ else none) := by
  simp only [reserve,DeclaredWorkspace.layout,DequeControl.dimensions.1,DequeControl.dimensions.2,
    DequeControl.owns_eq] at ok
  simp only [release,DequeControl.release_eq]
  split at ok
  · rename_i separate
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [if_pos separate]
    rfl
  · rename_i resident
    cases ok
    rw [if_neg resident]
    rfl

end RegScript.CSource.BatchCursor

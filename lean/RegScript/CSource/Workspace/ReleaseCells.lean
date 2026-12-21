import RegScript.CSource.Workspace.Finish
import RegScript.CSource.Workspace.Ownership

namespace RegScript.CSource.Workspace.Overflow

private theorem release_at (c : Cleanup) (j id : Nat) :
    (releases c)[j]? = some (.release (.cell id)) ↔ c.cells[j]?.join = some id := by
  unfold releases
  by_cases inside : j < c.cells.length
  · rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map,
      List.getElem?_eq_getElem inside]
    cases c.cells[j] <;> simp [cellPtr]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt inside),
      List.getElem?_eq_none (Nat.le_of_not_gt inside), List.length_map]
    cases j - c.cells.length <;> simp

/-- Each live cell has exactly one free in the imported finalizer.
Null entries may occur repeatedly. The table and optional callback
have their own events and cannot account for a cell release. -/
theorem free_once (a : Allocator) (t : Pool) (valid : t.valid) (distinct : t.distinct)
    (bytes : Nat) (callback : Store → UInt32) (external : Bool) (rest : Store)
    (i id : Nat) (live : t.live i = some id) :
    let c : Cleanup := ⟨t.cells,callback⟩
    let fields := tableFields c external t.error rest
    ∃ r, finish a c bytes fields = some r ∧
      ∀ j, r.trace[j]? = some (.release (.cell id)) ↔ j = i := by
  intro c fields
  have bound : c.cells.length < 2^64 := by
    change t.cells.length < 2^64
    unfold Pool.valid at valid
    omega
  unfold fields
  rw [table_finish a c bytes external t.error rest bound]
  refine ⟨_,rfl,?_⟩
  intro j
  have pos : i < t.cells.length := by
    by_cases h : i < t.cells.length
    · exact h
    · rw [Pool.live,List.getElem?_eq_none (Nat.le_of_not_gt h)] at live
      contradiction
  by_cases early : j < (releases c).length
  · rw [List.getElem?_append_left early,release_at]
    exact ⟨fun old => distinct id j i old live, fun eq => eq.symm ▸ live⟩
  · have ne : j ≠ i := by
      simp only [releases,List.length_append,List.length_map,List.length_cons,List.length_nil] at early
      change ¬j < t.cells.length + (0 + 1) at early
      omega
    rw [List.getElem?_append_right (Nat.le_of_not_gt early)]
    cases external <;> cases j - (releases c).length <;> simp [ne]

end RegScript.CSource.Workspace.Overflow

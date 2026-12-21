import RegScript.CSource.Workspace.Overflow

namespace RegScript.CSource.Workspace.Overflow

/-- A missing index and a null slot both have no live cell. -/
def Pool.live (t : Pool) (j : Nat) : Option Nat := t.cells[j]?.join

/-- The returned pointer identifies the requested slot after the call.
Any earlier borrowed cell retains its identity, even on failure. -/
structure Preserves (t : Pool) (i : Nat) (r : Result) : Prop where
  valid : r.pool.valid
  returned : r.pool.live i = r.cell
  stable : ∀ j id, t.live j = some id → r.pool.live j = some id

private theorem same (t : Pool) (valid : t.valid) (i : Nat) (cell : Option Nat)
    (atIndex : t.live i = cell) : Preserves t i ⟨cell,t⟩ :=
  ⟨valid,atIndex,fun _ _ h => h⟩

private theorem inserted (a : Allocator) (t : Pool) (valid : t.valid) (i fresh : Nat)
    (inside : i < t.cells.length) (empty : t.live i = none) :
    Preserves t i (allocate a t i fresh) := by
  unfold allocate
  split
  · refine ⟨?_,?_,?_⟩
    · simpa only [Pool.valid,Pool.insert,List.length_set] using valid
    · simp only [Pool.live,Pool.insert,List.getElem?_set_self inside,Option.join,Option.bind_some,id]
    · intro j id before
      have ne : i ≠ j := by
        intro eq
        rw [← eq,empty] at before
        contradiction
      simpa only [Pool.live,Pool.insert,List.getElem?_set_ne ne] using before
  · exact ⟨valid,empty,fun _ _ h => h⟩

private theorem grown (a : Allocator) (t : Pool) (valid : t.valid) (i fresh n : Nat)
    (missing : t.cells.length ≤ i) (inside : i < n) (room : n ≤ 1015 - t.slots) :
    Preserves t i (allocate a (t.extended n) i fresh) := by
  obtain ⟨len,preserved,cleared⟩ := extension t n (by omega)
  have ok : (t.extended n).valid :=
    ⟨valid.1,valid.2.1,by rw [len]; exact room⟩
  have empty : (t.extended n).live i = none := by rw [Pool.live,cleared _ missing inside]; rfl
  have next := inserted a (t.extended n) ok i fresh (by omega) empty
  refine ⟨next.valid,next.returned,?_⟩
  intro j id before
  apply next.stable j id
  by_cases old : j < t.cells.length
  · rwa [Pool.live,preserved j old]
  · rw [Pool.live,List.getElem?_eq_none (by omega)] at before
    contradiction

theorem preserves (a : Allocator) (realloc : Realloc) (t : Pool) (valid : t.valid)
    (bytes : Nat) (i : UInt32) (fresh : Nat) {r : Result}
    (ran : run a realloc t bytes i fresh = some r) : Preserves t i.toNat r := by
  rw [run_eq a realloc t valid] at ran
  cases ran
  unfold lookup
  split
  · rename_i hit
    have live : t.live i.toNat = t.cells[i.toNat] := by
      rw [Pool.live,List.getElem?_eq_getElem hit]
      rfl
    cases h : t.cells[i.toNat] with
    | some old => exact same t valid _ _ (live.trans h)
    | none => exact inserted a t valid _ _ hit (live.trans h)
  · rename_i miss
    have empty : t.live i.toNat = none := by
      rw [Pool.live,List.getElem?_eq_none (by omega)]
      rfl
    split
    · exact same t valid _ _ empty
    · rename_i allowed
      obtain ⟨_,inside,room,_⟩ := target_bounds valid (Nat.le_of_not_gt miss) (Nat.lt_of_not_ge allowed)
      dsimp only
      split
      · exact grown a t valid _ _ _ (Nat.le_of_not_gt miss) inside room
      · exact ⟨valid,empty,fun _ _ h => h⟩

/-- A live slot survives even an unsuccessful intervening request.
Reading it again needs no successful allocator reply. -/
theorem reuse_after (a : Allocator) (realloc : Realloc) (t : Pool) (valid : t.valid)
    (bytes : Nat) (i : UInt32) (fresh : Nat) {r : Result}
    (ran : run a realloc t bytes i fresh = some r) (j : UInt32) (id : Nat)
    (borrowed : t.live j.toNat = some id) (later : Allocator) (resizeLater : Realloc)
    (nextId : Nat) :
    run later resizeLater r.pool bytes j nextId = some ⟨some id,r.pool⟩ := by
  have done := preserves a realloc t valid bytes i fresh ran
  have live := done.stable _ _ borrowed
  unfold Pool.live at live
  by_cases hit : j.toNat < r.pool.cells.length
  · rw [List.getElem?_eq_getElem hit] at live
    change r.pool.cells[j.toNat] = some id at live
    rw [run_eq later resizeLater _ done.valid,lookup,dif_pos hit,live]
  · rw [List.getElem?_eq_none (by omega)] at live
    change none = some id at live
    cases live

end RegScript.CSource.Workspace.Overflow

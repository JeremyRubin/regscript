import RegScript.CSource.Workspace.Preservation

namespace RegScript.CSource.Workspace.Overflow

def Pool.distinct (t : Pool) : Prop :=
  ∀ x j k, t.live j = some x → t.live k = some x → j = k

def Pool.fresh (t : Pool) (x : Nat) : Prop := ∀ j, t.live j ≠ some x

private theorem allocated (a : Allocator) (t : Pool) (i x j y : Nat)
    (present : (allocate a t i x).pool.live j = some y) :
    t.live j = some y ∨ (j = i ∧ y = x) := by
  unfold allocate at present
  split at present
  · by_cases eq : i = j
    · subst j
      by_cases inside : i < t.cells.length
      · simp [Pool.insert, Pool.live, List.getElem?_set_self inside] at present
        exact .inr ⟨rfl,present.symm⟩
      · simp [Pool.insert, Pool.live, inside] at present
    · left
      simpa only [Pool.insert, Pool.live, List.getElem?_set_ne eq] using present
  · exact .inl present

private theorem origin (a : Allocator) (realloc : Realloc) (t : Pool) (valid : t.valid)
    (i : UInt32) (x j y : Nat) (present : (lookup a realloc t i x).pool.live j = some y) :
    t.live j = some y ∨ (j = i.toNat ∧ y = x) := by
  unfold lookup at present
  split at present
  · split at present
    · exact .inl present
    · exact allocated a t _ x j y present
  · rename_i miss
    split at present
    · exact .inl present
    · rename_i allowed
      dsimp only at present
      split at present
      · obtain ⟨grow,_,_,_⟩ := target_bounds valid (Nat.le_of_not_gt miss) (Nat.lt_of_not_ge allowed)
        obtain ⟨len,old,empty⟩ := extension t (target t i) (Nat.le_of_lt grow)
        rcases allocated a (t.extended (target t i)) i.toNat x j y present with cell | new
        · by_cases before : j < t.cells.length
          · rw [Pool.live,old j before] at cell
            exact .inl cell
          · by_cases within : j < target t i
            · rw [Pool.live,empty j (by omega) within] at cell
              contradiction
            · rw [Pool.live,List.getElem?_eq_none (by omega)] at cell
              contradiction
        · exact .inr new
      · exact .inl present

theorem distinct_after (a : Allocator) (realloc : Realloc) (t : Pool) (valid : t.valid)
    (bytes : Nat) (i : UInt32) (x : Nat) {r : Result}
    (ran : run a realloc t bytes i x = some r)
    (distinct : t.distinct) (fresh : t.fresh x) : r.pool.distinct := by
  rw [run_eq a realloc t valid] at ran
  cases ran
  intro y j k hj hk
  rcases origin a realloc t valid i x j y hj with old | ⟨rfl,rfl⟩
  · rcases origin a realloc t valid i x k y hk with other | ⟨_,rfl⟩
    · exact distinct y j k old other
    · exact (fresh j old).elim
  · rcases origin a realloc t valid i y k y hk with other | ⟨eq,_⟩
    · exact (fresh k other).elim
    · exact eq.symm

end RegScript.CSource.Workspace.Overflow

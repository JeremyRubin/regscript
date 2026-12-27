import RegScript.ZstdReadPlan

/-! Page lookback for one execution trace. Offsets are bytes, while the
decoder frontier and the lookback allowance count 2,048-byte pages.
A read of a pinned page still advances the frontier if it lies ahead. -/
namespace RegScript.ReadWindow

open Zstd.PageRead (lastUse)

/-- Each later read is pinned or at most `back` pages behind every earlier read. -/
def Within (pinned : Nat → Prop) (back : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise fun x y => pinned (y / 2048) ∨ x / 2048 ≤ y / 2048 + back

variable {xs : List Nat} {frontier p limit back cut x y : Nat} {pinned : Nat → Prop}

/-- A page lives through its own arrival. Each read of that page also
keeps it through the starting frontier and every preceding read. -/
theorem lastUse_le_iff :
    lastUse frontier xs p ≤ limit ↔
      p ≤ limit ∧ (∀ y ∈ xs, y / 2048 = p → frontier ≤ limit) ∧
      xs.Pairwise (fun x y => y / 2048 = p → x / 2048 ≤ limit) := by
  induction xs generalizing frontier with
  | nil => simp [lastUse]
  | cons x xs ih =>
    simp only [lastUse, Nat.max_le, ih, List.forall_mem_cons, List.pairwise_cons]
    constructor
    · rintro ⟨head, bound, tail, pairs⟩
      refine ⟨bound, ⟨?_, fun y hy h => (tail y hy h).1⟩,
        fun y hy h => (tail y hy h).2, pairs⟩
      intro same
      rw [if_pos same.symm] at head
      exact (Nat.max_le.mp head).1
    · rintro ⟨bound, ⟨head, tail⟩, first, pairs⟩
      refine ⟨?_, bound, fun y hy h => ⟨tail y hy h, first y hy h⟩, pairs⟩
      split
      · rename_i same
        exact Nat.max_le.mpr ⟨head same.symm, same ▸ bound⟩
      exact bound

/-- Reading `y` after `x` keeps the page of `y` live through the page of `x`,
even when `x` belongs to a pinned page. -/
theorem late_read (ordered : [x, y].Sublist xs) :
    x / 2048 ≤ lastUse 0 xs (y / 2048) := by
  have h := lastUse_le_iff.mp (Nat.le_refl (lastUse 0 xs (y / 2048)))
  exact List.pairwise_iff_forall_sublist.mp h.2.2 ordered rfl

theorem lastUse_le (h : Within pinned back xs) :
    ∀ p, ¬ pinned p → lastUse 0 xs p ≤ p + back := by
  intro p free
  refine lastUse_le_iff.mpr ⟨Nat.le_add_right .., fun _ _ _ => Nat.zero_le _, ?_⟩
  refine List.Pairwise.imp ?_ h
  intro x y ordered same
  subst p
  exact ordered.resolve_left free

/-- The pairwise test is exact for the execution part of the lifetime. -/
theorem within_iff :
    Within pinned back xs ↔ ∀ p, ¬ pinned p → lastUse 0 xs p ≤ p + back := by
  refine ⟨lastUse_le, fun bound => List.pairwise_iff_forall_sublist.mpr ?_⟩
  intro x y ordered
  by_cases pin : pinned (y / 2048)
  · exact .inl pin
  exact .inr (Nat.le_trans (late_read ordered) (bound _ pin))

/-- If all pinned pages form a prefix, deleting their reads preserves
the exact lookback test. Such reads cannot push the frontier past main. -/
theorem prefix_iff :
    Within (fun p => p < cut) back xs ↔
      (xs.filter (fun x => decide (cut ≤ x / 2048))).Pairwise
        (fun x y => x / 2048 ≤ y / 2048 + back) := by
  simp only [Within, List.pairwise_filter, decide_eq_true_eq]
  constructor
  · exact List.Pairwise.imp (fun h _ after => h.resolve_left (Nat.not_lt_of_le after))
  · refine List.Pairwise.imp ?_
    intro x y main
    by_cases pin : y / 2048 < cut
    · exact .inl pin
    by_cases early : x / 2048 < cut
    · exact .inr (by omega)
    exact .inr (main (Nat.le_of_not_lt early) (Nat.le_of_not_lt pin))

/-- Forward main reads can be interleaved with arbitrary calls into a
pinned prefix of routines without extending any unpinned page lifetime. -/
theorem forward_main (main : (xs.filter (fun x => decide (cut ≤ x / 2048))).Pairwise (· ≤ ·)) :
    Within (fun p => p < cut) 0 xs :=
  prefix_iff.mpr (main.imp (fun h => Nat.div_le_div_right h))

/-- A stretch of forward reads or all visits to one REPEAT body.
Only the span of offsets is bounded. The number of reads is unrestricted. -/
def Chunk (reads : List Nat) : Prop :=
  reads.Pairwise (· ≤ ·) ∨ ∃ start, ∀ x ∈ reads, start ≤ x ∧ x < start + 255

/-- A 255-byte body can straddle one page boundary. Its reads can occur
in any order, including arbitrary nested repetitions. Across chunks the
main offsets move forward, with pinned routine calls omitted. -/
theorem main_chunks {chunks : List (List Nat)}
    (layout : xs.filter (fun x => decide (cut ≤ x / 2048)) = chunks.flatten)
    (ordered : chunks.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x ≤ y))
    (each : ∀ chunk ∈ chunks, Chunk chunk) : Within (fun p => p < cut) 1 xs := by
  rw [prefix_iff, layout, List.pairwise_flatten]
  refine ⟨?_, ordered.imp ?_⟩
  · intro chunk member
    rcases each chunk member with forward | ⟨start, inside⟩
    · exact forward.imp (fun step => by omega)
    refine List.pairwise_iff_forall_sublist.mpr ?_
    intro x y pair
    have := inside x (pair.subset (by simp))
    have := inside y (pair.subset (by simp))
    omega
  · intro a b cross x hx y hy
    have := cross x hx y hy
    omega

-- Calls can revisit both pages of a pinned prefix in either order.
example : Within (fun p => p < 2) 0 [4096, 2048, 0, 6144, 0, 2048, 6145] :=
  forward_main (by decide)

-- A pinned page above main can push a subsequent main read out of range.
example : ¬ Within (fun p => p = 3) 1 [6144, 4095] := by
  intro h
  exact (by decide : ¬ lastUse 0 [6144, 4095] 1 ≤ 1 + 1) (lastUse_le h 1 (by decide))

end RegScript.ReadWindow

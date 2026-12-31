import RegScript.ScheduleBounds

/-! P2 layouts that share slots over time. At each arrival, reserve the
preceding eight pages for unrestricted match history. Only older pages
still needed for execution compete for the other 55 slots. -/
namespace RegScript.GoodSchedule

open ExecutionReads (ActiveTrace)
open Zstd

variable {body : List WordEncoding.Byte} {physical : Nat} {result : Zstd.Result}
  {n i p : Nat} {last : Nat → Nat}

/-- Page indices outside the rolling window with a read still to come.
`last` is any upper bound on execution lifetimes across all paths. -/
def far (last : Nat → Nat) (i : Nat) : List Nat :=
  (List.range (i - 8)).filter (fun p => i ≤ last p)

theorem mem_far : p ∈ far last i ↔ p + 8 < i ∧ i ≤ last p := by
  simp only [far, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

private theorem distinct : (far last i).Nodup := List.nodup_range.filter _

/-- The upper bound need only cover one in-bounds trace per resident
success. Different arrivals can have entirely different old pages. -/
theorem shared_of_lifetimes
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (reads : ∀ ctx host args remaining state,
      Extensions.run ctx host result.output.toList args remaining = some state →
      ∃ xs, ActiveTrace ctx host result.output.toList args remaining xs ∧
        (∀ x ∈ xs, x < result.output.toList.length) ∧
        ∀ p, PageRead.lastUse 0 xs p ≤ last p)
    (room : ∀ i < (result.output.size + 2047) / 2048, (far last i).length ≤ 55) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) := by
  apply of_family (family := fun f => ∀ p, f p ≤ last p) ok large reads
  apply fits_window (pins := far last) (window := 8)
  · intro i hi
    have := room i hi
    omega
  intro p i _ hi live free
  rcases (UniversalSchedule.le_envelope_iff hi).mp live with use | ⟨f, allowed, use⟩
  · exact Nat.le_trans use (Native.lastUse_p2 ok large p)
  rw [mem_far] at free
  have := allowed p
  omega

/-- List the pages allowed to outlive the history window. The count
can increase only when such a page reaches age nine. Even then, skip
the first 55 candidates in ascending page order. -/
theorem deadlines {candidates : List Nat}
    (covers : ∀ p, p + 9 < n → p + 8 < last p → p ∈ candidates)
    (check : ∀ p ∈ candidates, p + 9 < n →
      55 < (candidates.filter (· ≤ p)).length →
      (far last (p + 9)).length ≤ 55) :
    ∀ i < n, (far last i).length ≤ 55 := by
  intro i hi
  induction i with
  | zero => simp [far]
  | succ i ih =>
    by_cases added : ∃ p ∈ far last (i + 1), p + 9 = i + 1
    · obtain ⟨p, hp, eq⟩ := added
      rw [← eq] at hi ⊢
      have h := mem_far.mp hp
      by_cases large : 55 < (candidates.filter (· ≤ p)).length
      · exact check p (covers p hi (by omega)) hi large
      have sub : far last (p + 9) ⊆ candidates.filter (· ≤ p) := by
        intro q hq
        have := mem_far.mp hq
        exact List.mem_filter.mpr ⟨covers q (by omega) (by omega), decide_eq_true (by omega)⟩
      exact Nat.le_trans (distinct.length_le_of_subset sub) (by omega)
    · have sub : far last (i + 1) ⊆ far last i := by
        intro p hp
        have ne : p + 9 ≠ i + 1 := fun e => added ⟨p, hp, e⟩
        have := mem_far.mp hp
        exact mem_far.mpr (by omega)
      exact Nat.le_trans (distinct.length_le_of_subset sub) (ih (by omega))

/-- Routines end before main page m. Let the last 55 pages live
indefinitely. Earlier pages only have to finish by age 63. -/
theorem routine_tail {m : Nat}
    (rule : ∀ p, p + 8 < last p → p < m ∧ (m ≤ p + 55 ∨ last p ≤ p + 63)) :
    ∀ i < n, (far last i).length ≤ 55 := by
  intro i _
  have sub : far last i ⊆ List.range' (min (i - 63) (m - 55)) 55 := by
    intro p hp
    have h := mem_far.mp hp
    have := rule p (by omega)
    exact List.mem_range'_1.mpr (by omega)
  simpa using distinct.length_le_of_subset sub

/-- Pages needing extended life are multiples of stride. Each may live
through age 8 + 55 * stride. The decoder still gets all eight pages. -/
theorem stride {s : Nat} (positive : 0 < s)
    (rule : ∀ p, p + 8 < last p → s ∣ p ∧ last p ≤ p + 8 + 55 * s) :
    ∀ i < n, (far last i).length ≤ 55 := by
  intro i _
  let top := (i - 9) / s
  have sub : far last i ⊆ (List.range' (top - 54) 55).map (· * s) := by
    intro p hp
    have h := mem_far.mp hp
    obtain ⟨⟨k, hk⟩, limit⟩ := rule p (by omega)
    rw [Nat.mul_comm] at hk
    have ub : k ≤ top := (Nat.le_div_iff_mul_le positive).mpr (by omega)
    have base : top * s ≤ i - 9 := Nat.div_mul_le_self _ _
    have lb : top < k + 55 := by
      apply Nat.lt_of_mul_lt_mul_right (a := s)
      rw [Nat.add_mul]
      omega
    exact List.mem_map.mpr ⟨k, List.mem_range'_1.mpr (by omega), hk.symm⟩
  simpa using distinct.length_le_of_subset sub

/-- Arbitrary execution reads among 56 fixed pages, at any offsets.
The highest one never needs to be pinned. No execution can advance
the frontier past it, even if different paths visit different subsets. -/
theorem automatic_sparse {touched : List Nat}
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (reads : ∀ ctx host args remaining state,
      Extensions.run ctx host result.output.toList args remaining = some state →
      ∃ xs, ActiveTrace ctx host result.output.toList args remaining xs ∧
        ∀ x ∈ xs, x < result.output.toList.length ∧ x / 2048 ∈ touched)
    (small : touched.length ≤ 56) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) := by
  let high := touched.max?.getD 0
  have size : (touched.erase high).length ≤ 55 := by
    cases h : touched.max? with
    | none => simp [List.max?_eq_none_iff.mp h]
    | some p =>
      have member : high ∈ touched := by simpa [high, h] using List.max?_mem h
      rw [List.length_erase_of_mem member]
      omega
  apply automatic_p2 (back := 0) ok large _ size (by decide)
  intro ctx host args remaining state success
  obtain ⟨xs, trace, bounds⟩ := reads _ _ _ _ _ success
  refine ⟨xs, trace, fun x hx => (bounds x hx).1, ?_⟩
  apply List.pairwise_iff_forall_sublist.mpr
  intro x y pair
  by_cases same : y / 2048 = high
  · rw [same]
    exact .inr (List.le_max?_getD_of_mem (bounds x (pair.subset (by simp))).2)
  exact .inl ((List.mem_erase_of_ne same).mpr (bounds y (pair.subset (by simp))).2)

end RegScript.GoodSchedule

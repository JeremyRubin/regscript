import Init

/-! Slot replacement for one forward pass. The input `last p` is the
last decoder frontier needing page `p`, inclusive, from either match
sources or VM reads. A page is allocated before any of its bytes are
decoded. The tape here is the list of unpacked slot numbers. -/
namespace RegScript.PageSchedule

/-- The older pages still needed when page `i` arrives. -/
def prior (last : Nat → Nat) (i : Nat) : List Nat :=
  (List.range i).filter (fun p => i ≤ last p)

/-- The incoming page needs one slot in addition to these older pages. -/
def Fits (slots count : Nat) (last : Nat → Nat) : Prop :=
  ∀ i < count, (prior last i).length < slots

/-- Initial placements are implicit. A missing choice gives an invalid slot. -/
def slot (slots : Nat) (tape : List Nat) (i : Nat) : Nat :=
  if i < slots then i else tape[i - slots]?.getD slots

/-- Every slot is in range. No page is overwritten before its last use. -/
def Valid (slots count : Nat) (last : Nat → Nat) (tape : List Nat) : Prop :=
  tape.length = count - slots ∧
    ∀ i < count, slot slots tape i < slots ∧
      ∀ p ∈ prior last i, slot slots tape p ≠ slot slots tape i

/-- Choose the lowest slot free at the next arrival, failing if all are live. -/
def greedy (slots : Nat) (last : Nat → Nat) : Nat → Option (List Nat)
  | 0 => some []
  | i + 1 =>
    if i < slots then some []
    else do
      let tape ← greedy slots last i
      let busy := (prior last i).map (slot slots tape)
      let s ← (List.range slots).find? (fun s => s ∉ busy)
      return tape ++ [s]

private theorem mem_prior {last : Nat → Nat} {i p : Nat} :
    p ∈ prior last i ↔ p < i ∧ i ≤ last p := by
  simp [prior]

/-- All live pages must occupy distinct slots at each arrival. -/
theorem Valid.fits {slots count last tape} (valid : Valid slots count last tape) :
    Fits slots count last := by
  intro i hi
  have distinct : (slot slots tape i :: (prior last i).map (slot slots tape)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro m
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp m
      exact (valid.2 i hi).2 p hp eq
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range.filter _)
      intro p q hp hq pq
      -- If p survives through i it also had to survive q's arrival.
      have qi := (mem_prior.mp hq).1
      have alive := Nat.le_trans (Nat.le_of_lt qi) (mem_prior.mp hp).2
      exact (valid.2 q (Nat.lt_trans qi hi)).2 p (mem_prior.mpr ⟨pq, alive⟩)
  have sub : slot slots tape i :: (prior last i).map (slot slots tape) ⊆ List.range slots := by
    intro s hs
    rw [List.mem_range]
    rcases List.mem_cons.mp hs with rfl | m
    · exact (valid.2 i hi).1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
      exact (valid.2 p (Nat.lt_trans (mem_prior.mp hp).1 hi)).1
  simpa [Nat.lt_iff_add_one_le] using distinct.length_le_of_subset sub

private theorem free_slot {slots : Nat} {busy : List Nat} (room : busy.length < slots) :
    ∃ s, (List.range slots).find? (fun s => s ∉ busy) = some s ∧ s < slots ∧ s ∉ busy := by
  cases h : (List.range slots).find? (fun s => s ∉ busy) with
  | none =>
    have full : List.range slots ⊆ busy := by
      intro s hs
      simpa using (List.find?_eq_none.mp h s hs)
    have := List.nodup_range.length_le_of_subset full
    simp only [List.length_range] at this
    omega
  | some s =>
    exact ⟨s, rfl, List.mem_range.mp (List.mem_of_find?_eq_some h), by
      simpa using List.find?_some h⟩

/-- The lowest-free-slot rule produces a valid tape whenever the live pages fit. -/
theorem greedy_of_fits {slots count last} (fits : Fits slots count last) :
    ∃ tape, greedy slots last count = some tape ∧ Valid slots count last tape := by
  induction count with
  | zero => exact ⟨[], rfl, by simp [Valid]⟩
  | succ i ih =>
    by_cases filling : i < slots
    · refine ⟨[], by simp [greedy, filling], by simp; omega, ?_⟩
      intro j hj
      have js : j < slots := by omega
      refine ⟨by simp [slot, js], ?_⟩
      intro p hp
      have pj := (mem_prior.mp hp).1
      simp [slot, js, Nat.lt_trans pj js, Nat.ne_of_lt pj]
    · obtain ⟨tape, hg, valid⟩ := ih (fun j hj => fits j (by omega))
      obtain ⟨s, choice, bound, free⟩ := free_slot
        (show ((prior last i).map (slot slots tape)).length < slots by
          simpa using fits i (by omega))
      have len := valid.1
      have old (p : Nat) (h : p < i) : slot slots (tape ++ [s]) p = slot slots tape p := by
        unfold slot
        split
        · rfl
        · rw [List.getElem?_append_left (by omega)]
      have new : slot slots (tape ++ [s]) i = s := by
        simp [slot, filling, len]
      refine ⟨tape ++ [s], ?_, by simp; omega, ?_⟩
      · simp only [greedy, if_neg filling, hg, Option.bind_eq_bind, Option.bind_some,
          choice, Option.pure_def]
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
      · rw [new]
        refine ⟨bound, ?_⟩
        intro p hp
        rw [old p (mem_prior.mp hp).1]
        exact fun eq => free (List.mem_map.mpr ⟨p, hp, eq⟩)
      · rw [old j lt]
        refine ⟨(valid.2 j lt).1, ?_⟩
        intro p hp
        rw [old p (Nat.lt_trans (mem_prior.mp hp).1 lt)]
        exact (valid.2 j lt).2 p hp

/-- The largest simultaneous live set, including each incoming page, is
the exact capacity needed for a forward schedule. -/
theorem feasible_iff (slots count : Nat) (last : Nat → Nat) :
    (∃ tape, Valid slots count last tape) ↔ Fits slots count last := by
  constructor
  · rintro ⟨_, h⟩
    exact h.fits
  · intro fits
    obtain ⟨tape, _, v⟩ := greedy_of_fits fits
    exact ⟨tape, v⟩

/-- With 64 slots the greedy tape needs one six-bit choice for each
arrival after the first 64 pages. -/
theorem six_bit_tape {count last} (fits : Fits 64 count last) :
    ∃ tape, greedy 64 last count = some tape ∧ Valid 64 count last tape ∧
      tape.length = count - 64 ∧ ∀ i (h : i < tape.length), tape[i] < 2 ^ 6 := by
  obtain ⟨tape, hg, valid⟩ := greedy_of_fits fits
  refine ⟨tape, hg, valid, valid.1, ?_⟩
  intro i hi
  have len := valid.1
  have bound := (valid.2 (i + 64) (by omega)).1
  simpa [slot, show ¬i + 64 < 64 by omega, List.getElem?_eq_getElem hi] using bound

-- Keep page 0 until page 3. Its neighbors can reuse slot 1.
example : greedy 2 (fun p => if p = 0 then 3 else p) 4 = some [1, 1] := by decide
example : greedy 2 (fun _ => 3) 4 = none := by decide

end RegScript.PageSchedule

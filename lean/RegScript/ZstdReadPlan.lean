import RegScript.ZstdPageRead

/-! Derive inclusive page lifetimes from an ordered execution trace. A
backward read needs its page through the highest page reached so far.
These lifetimes and match lifetimes share the same placement tape. -/
namespace RegScript.Zstd.PageRead

open PageSchedule (Valid)

/-- The page at the end of the forward decoding pass needed by these reads. -/
def finish (frontier : Nat) (offsets : List Nat) : Nat :=
  offsets.foldl (fun f x => max f (x / 2048)) frontier

/-- Record the frontier at each read of a page, including its own
arrival even when execution never visits it. -/
def lastUse (frontier : Nat) : List Nat → Nat → Nat
  | [], p => p
  | x :: xs, p =>
    let next := max frontier (x / 2048)
    max (if p = x / 2048 then next else p) (lastUse next xs p)

/-- A shared tape must preserve each page for both sets of uses. -/
theorem valid_max_iff {slots count : Nat} {a b : Nat → Nat} {choices : List Nat} :
    Valid slots count (fun p => max (a p) (b p)) choices ↔
      Valid slots count a choices ∧ Valid slots count b choices := by
  simp only [PageSchedule.Valid, PageSchedule.prior, List.mem_filter, List.mem_range,
    decide_eq_true_eq, show ∀ i a b : Nat, i ≤ max a b ↔ i ≤ a ∨ i ≤ b by omega]
  constructor
  · intro h
    exact ⟨⟨h.1, fun i hi => ⟨(h.2 i hi).1, fun p hp =>
      (h.2 i hi).2 p ⟨hp.1, Or.inl hp.2⟩⟩⟩,
      ⟨h.1, fun i hi => ⟨(h.2 i hi).1, fun p hp =>
      (h.2 i hi).2 p ⟨hp.1, Or.inr hp.2⟩⟩⟩⟩
  · rintro ⟨ha,hb⟩
    refine ⟨ha.1, fun i hi => ⟨(ha.2 i hi).1, ?_⟩⟩
    rintro p ⟨hp, h | h⟩
    · exact (ha.2 i hi).2 p ⟨hp,h⟩
    · exact (hb.2 i hi).2 p ⟨hp,h⟩

theorem valid_unpacked (tape : ByteArray) (count : Nat) (last : Nat → Nat) :
    Valid 64 count last (unpackChoices wordRead tape count) ↔
      ∀ i < count, ∀ p < i, i ≤ last p → pageSlot wordRead tape i ≠ pageSlot wordRead tape p := by
  simp only [PageSchedule.Valid, PageSchedule.prior, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro h i hi p lo needed
    rw [← slot_unpacked _ _ hi, ← slot_unpacked _ _ (Nat.lt_trans lo hi)]
    exact Ne.symm ((h.2 i hi).2 p ⟨lo, needed⟩)
  · intro h
    refine ⟨by simp [unpackChoices], ?_⟩
    intro i hi
    rw [slot_unpacked _ _ hi]
    refine ⟨pageSlot_bound _ _, ?_⟩
    rintro p ⟨lo,needed⟩
    rw [slot_unpacked _ _ (Nat.lt_trans lo hi)]
    exact Ne.symm (h i hi p lo needed)

private theorem valid_one (tape : ByteArray) {size page next : Nat}
    (present : page < (size+2047)/2048) (reached : next < (size+2047)/2048) :
    Valid 64 ((size+2047)/2048) (fun p => if p = page then next else p)
      (unpackChoices wordRead tape ((size+2047)/2048)) ↔
      next ≤ expires tape size page := by
  rw [valid_unpacked, expires_iff tape present, live_iff]
  constructor
  · intro ok
    exact ⟨reached, fun i lo hi => ok i (by omega) page lo (by simpa)⟩
  · rintro ⟨_, live⟩ i _ p lo needed
    split at needed
    · subst p
      exact live i lo needed
    · omega

private theorem check_cons (tape : ByteArray) (size f x : Nat) (xs : List Nat) :
    check tape size f (x :: xs) =
      (touch tape size f x).bind fun next => check tape size next xs := by
  simp only [check, List.foldlM_cons, Option.bind_eq_bind]

theorem check_bounds {tape size f xs stop} (ok : check tape size f xs = some stop) :
    ∀ x ∈ xs, x < size := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    simp only [check_cons, touch] at ok
    split at ok
    · rename_i h
      exact List.forall_mem_cons.mpr ⟨h.1, ih (f := max f (x/2048)) ok⟩
    · contradiction

theorem check_eq_iff (tape : ByteArray) {size f stop : Nat} (xs : List Nat)
    (within : ∀ x ∈ xs, x < size) (start : f ≤ (size-1)/2048) :
    check tape size f xs = some stop ↔ stop = finish f xs ∧
      Valid 64 ((size+2047)/2048) (lastUse f xs)
        (unpackChoices wordRead tape ((size+2047)/2048)) := by
  induction xs generalizing f with
  | nil =>
    rw [valid_unpacked]
    simp [check, finish, lastUse, eq_comm]
    omega
  | cons x xs ih =>
    have hx := within x (by simp)
    have tail := ih (f := max f (x/2048)) (fun y hy => within y (by simp [hy])) (by omega)
    rw [check_cons]
    simp only [touch, hx, true_and, finish, List.foldl_cons, lastUse, valid_max_iff,
      valid_one tape (size := size) (page := x/2048) (next := max f (x/2048)) (by omega) (by omega)]
    by_cases fresh : max f (x/2048) ≤ expires tape size (x/2048)
    · simpa [finish, fresh] using tail
    · simp [fresh]

/-- A schedule is valid for the whole execution trace exactly when
all its ordered byte reads succeed. This includes the empty trace. -/
theorem check_iff_valid (tape : ByteArray) {size : Nat} (xs : List Nat)
    (within : ∀ x ∈ xs, x < size) :
    (∃ stop, check tape size 0 xs = some stop) ↔
      Valid 64 ((size+2047)/2048) (lastUse 0 xs)
        (unpackChoices wordRead tape ((size+2047)/2048)) := by
  simp only [check_eq_iff tape xs within (Nat.zero_le _), exists_eq_left]

theorem combined_iff (tape : ByteArray) {size : Nat} (xs : List Nat)
    (within : ∀ x ∈ xs, x < size) (matchLast : Nat → Nat) :
    Valid 64 ((size+2047)/2048) (fun p => max (matchLast p) (lastUse 0 xs p))
        (unpackChoices wordRead tape ((size+2047)/2048)) ↔
      Valid 64 ((size+2047)/2048) matchLast (unpackChoices wordRead tape ((size+2047)/2048)) ∧
      ∃ stop, check tape size 0 xs = some stop := by
  rw [valid_max_iff, check_iff_valid tape xs within]

end RegScript.Zstd.PageRead

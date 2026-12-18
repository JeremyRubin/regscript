import RegScript.ZstdOutput
import RegScript.PageSchedule

/-! P2 match sources. Before the first read of page `current` the
decoder has already installed `current + 1` pages. Replacing a slot
therefore invalidates the old page even at destination offset zero. -/
namespace RegScript.Zstd

/-- Contents of one entry of the owner array after installing a prefix
of pages. Only an assignment to this slot changes the entry. -/
def owner (slot : Nat → Nat) (s : Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 => if slot i = s then some i else owner slot s i

private theorem owner_iff (slot : Nat → Nat) (src n : Nat) :
    owner slot (slot src) n = some src ↔
      src < n ∧ ∀ i, src < i → i < n → slot i ≠ slot src := by
  induction n with
  | zero => simp [owner]
  | succ n ih =>
    rw [owner]
    split <;> grind

theorem live_iff_owner (slot : Nat → Nat) {src current : Nat} (arrived : src ≤ current) :
    live slot src current ↔ owner slot (slot src) (current + 1) = some src := by
  simp only [live_iff, owner_iff, Nat.lt_succ_iff, arrived, true_and]

/-- The native owner test and the logical source check agree at each
fragment boundary, including when source and destination share a page. -/
theorem available_iff_owner (slot : Nat → Nat) (p d : Nat) :
    available slot p d ↔
      owner slot (slot ((p - d) / 2048)) (p / 2048 + 1) = some ((p - d) / 2048) := by
  exact live_iff_owner slot (by omega)

theorem live_of_valid {slots count last tape} (valid : PageSchedule.Valid slots count last tape)
    {src current : Nat} (present : current < count) (needed : current ≤ last src) :
    live (PageSchedule.slot slots tape) src current := by
  rw [live_iff]
  intro i lo hi
  exact Ne.symm ((valid.2 i (by omega)).2 src (by simp [PageSchedule.prior]; omega))

/-- The schedule proof uses a list of unpacked choices. The decoder reads
the six bits for a page directly from the already admitted tape. -/
def unpackChoices (read : ReadBits) (tape : ByteArray) (count : Nat) : List Nat :=
  (List.range (count - 64)).map fun i => read tape (i * 6) 6

theorem slot_unpacked (read : ReadBits) (tape : ByteArray) {count i : Nat} (hi : i < count) :
    PageSchedule.slot 64 (unpackChoices read tape count) i = pageSlot read tape i := by
  unfold PageSchedule.slot pageSlot
  split
  · rfl
  · have h : i - 64 < (List.range (count - 64)).length := by simp; omega
    simp [unpackChoices, List.getElem?_eq_getElem h]

/-- A last-use bound for each visited source byte suffices for every
page fragment of a match. Include any VM reads in the last-use
bounds before selecting the tape. -/
theorem match_of_valid {count last read tape}
    (valid : PageSchedule.Valid 64 count last (unpackChoices read tape count))
    {p d n : Nat} (backed : d ≤ p)
    (visits : ∀ j < n, (p + j) / 2048 < count ∧
      (p + j) / 2048 ≤ last ((p + j - d) / 2048)) :
    checkPieces (pageSlot read tape) p d (ZstdMatch.pagePieces p d n) := by
  rw [checkPieces_eq _ _ _ _ backed]
  simp only [checkBytes, List.all_eq_true, List.mem_range]
  intro j hj
  obtain ⟨present, needed⟩ := visits j hj
  unfold available
  rw [live_iff]
  intro i lo hi
  have different := (live_iff ..).mp (live_of_valid valid present needed) i lo hi
  rw [slot_unpacked _ _ (by omega), slot_unpacked _ _ (by omega)] at different
  exact different

end RegScript.Zstd

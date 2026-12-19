import RegScript.ZstdPhysical

namespace RegScript.Zstd.Physical
open FourHNative (Memory copyBytes)

private theorem replay_congr (slot : Nat → Nat) (initial : Memory) {a b : Memory} {pos : Nat}
    (same : ∀ j < pos, a j = b j) (i : Nat) :
    replay slot initial a pos i = replay slot initial b pos i := by
  induction pos with
  | zero => rfl
  | succ pos ih =>
    simp only [replay, same pos (by omega), ih (fun j hj => same j (by omega))]

/-- A write confined to one page extends the physical replay by a single
contiguous interval, even when the slot previously held another page. -/
private theorem replay_append (slot : Nat → Nat) (initial bytes : Memory) {pos width : Nat}
    (inside : pos%2048+width ≤ 2048) (i : Nat) :
    replay slot initial bytes (pos+width) i =
      if address slot pos ≤ i ∧ i < address slot pos + width then
        bytes (pos + (i - address slot pos))
      else replay slot initial bytes pos i := by
  induction width with
  | zero => rw [if_neg (by omega)]; rfl
  | succ width ih =>
    rw [Nat.add_succ, replay, address_add slot (p := pos) (i := width) (by omega)]
    dsimp only
    by_cases last : i = address slot pos + width
    · rw [if_pos last, if_pos (by omega), show i - address slot pos = width by omega]
    · rw [if_neg last, ih (by omega)]
      split <;> split <;> first | rfl | omega

/-- Replaying a logical copy overwrites exactly its destination span.
The source values are taken from the logical memory before the copy. -/
theorem copy_replay (slot : Nat → Nat) (initial bytes : Memory) {pos dist width : Nat}
    (inside : pos%2048+width ≤ 2048) (i : Nat) :
    replay slot initial (copyBytes bytes (pos-dist) pos width) (pos+width) i =
      if address slot pos ≤ i ∧ i < address slot pos + width then
        bytes (pos-dist + (i-address slot pos))
      else replay slot initial bytes pos i := by
  have same : ∀ j < pos, copyBytes bytes (pos-dist) pos width j = bytes j := by
    intro j hj
    rw [copyBytes, if_neg (by omega)]
  rw [replay_append slot initial _ inside, replay_congr slot initial same]
  split
  · rw [copyBytes, if_pos (by omega), Nat.add_sub_cancel_left]
  · rfl

end RegScript.Zstd.Physical

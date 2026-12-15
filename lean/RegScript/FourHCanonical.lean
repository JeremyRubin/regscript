import RegScript.FourHWire

/-! The native canonical-code builder checks capacity at every width and
requires an exactly full tree after the last width. The wire specification
instead sums the number of leaves occupied by all symbols. -/
namespace RegScript.FourHCanonical

open FourHWire

/-- Number of slots occupied at the deepest width. -/
def occupied : List Nat → Nat
  | [] => 0
  | n :: ns => n * 2 ^ ns.length + occupied ns

/-- State of the first-code loop just before visiting the next width. -/
def fits (first room : Nat) : List Nat → Prop
  | [] => first = room
  | n :: ns => first + n ≤ room ∧ fits (2 * (first+n)) (2*room) ns

theorem fits_iff (ns : List Nat) (first room : Nat) :
    fits first room ns ↔ first * 2^ns.length + 2*occupied ns = room * 2^ns.length := by
  induction ns generalizing first room with
  | nil => simp [fits, occupied]
  | cons n ns ih =>
    rw [fits, ih, occupied, List.length_cons, Nat.pow_succ]
    have scale := Nat.two_pow_pos ns.length
    constructor
    · rintro ⟨_, eq⟩
      simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm,
        Nat.mul_assoc, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using eq
    · intro eq
      have expanded : 2*(first+n)*2^ns.length + 2*occupied ns = 2*room*2^ns.length := by
        simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm,
          Nat.mul_assoc, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using eq
      refine ⟨?_, expanded⟩
      have bound : (first+n)*(2*2^ns.length) ≤ room*(2*2^ns.length) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (first+n) 2, ← Nat.mul_assoc, Nat.mul_comm room 2]
        omega
      exact Nat.le_of_mul_le_mul_right bound (by omega)

/-- The first width has two available words and canonical codes start at zero. -/
theorem complete_iff (ns : List Nat) :
    fits 0 2 ns ↔ occupied ns = 2^ns.length := by
  rw [fits_iff]
  simp only [Nat.zero_mul, Nat.zero_add]
  omega

def counts (code : Code) (start levels : Nat) :=
  (List.range' start levels).map fun w => code[w]!.size

private theorem occupied_sum (code : Code) (start levels : Nat) :
    occupied (counts code start levels) =
      ((List.range' start levels).map fun w => code[w]!.size * 2^(start+levels-1-w)).sum := by
  induction levels generalizing start with
  | zero => simp [counts, occupied]
  | succ n ih =>
    simp only [counts, List.range'_succ, List.map_cons, occupied, List.length_map,
      List.length_range', List.sum_cons]
    rw [← counts, ih]
    congr 1
    · simp
    · congr 1
      apply List.map_congr_left
      intro w _
      congr 2
      omega

private theorem sum_loop (xs : List Nat) (weight : Nat → Nat) (acc : Nat) :
    xs.foldl (fun a w => a + weight w) acc =
      acc + (xs.map weight).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons n ns ih => simp [ih, Nat.add_assoc]

theorem occupied_eq_kraft (code : Code) (limit : Nat) :
    occupied (counts code 1 limit) = kraftSlots code limit := by
  rw [occupied_sum]
  unfold kraftSlots
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, sum_loop,
    Nat.add_comm 1 limit]

theorem native_complete_iff (code : Code) (limit : Nat) :
    fits 0 2 (counts code 1 limit) ↔ kraftSlots code limit = 2^limit := by
  rw [complete_iff, occupied_eq_kraft]
  simp [counts]

end RegScript.FourHCanonical

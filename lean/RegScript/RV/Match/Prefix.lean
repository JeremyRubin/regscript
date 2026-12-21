import RegScript.ZstdOutput

namespace RegScript.RVPagedMatch
open Zstd ZstdMatch

/-- Fragments completed before the first owner mismatch. The rejected
fragment never contributes to the cursor or the copy schedule. -/
def completed (slot : Nat → Nat) (pos dist : Nat) : List Nat → List Nat
  | [] => []
  | n :: rest => if available slot pos dist then
      n :: completed slot (pos+n) dist rest else []

theorem completed_all {slot : Nat → Nat} {pos dist : Nat} {parts : List Nat}
    (checked : checkPieces slot pos dist parts) :
    completed slot pos dist parts = parts := by
  induction parts generalizing pos with
  | nil => rfl
  | cons n rest ih =>
    rw [checkPieces, Bool.and_eq_true] at checked
    rw [completed, if_pos checked.1, ih checked.2]

theorem completed_stale {slot : Nat → Nat} {pos dist len : Nat}
    (nonempty : 0 < len) (stale : ¬available slot pos dist) :
    completed slot pos dist (pagePieces pos dist len) = [] := by
  rw [pagePieces, dif_pos nonempty, completed, if_neg stale]

theorem failed_head {slot : Nat → Nat} {pos dist len : Nat}
    (nonempty : 0 < len) (stale : ¬available slot pos dist) :
    ¬checkPieces slot pos dist (pagePieces pos dist len) := by
  rw [pagePieces, dif_pos nonempty, checkPieces, Bool.and_eq_true]
  exact fun h => stale h.1

/-- Truncating at a stale source cannot extend either the output or
the number of fragments the host must run. -/
theorem completed_bounds (slot : Nat → Nat) (pos dist len : Nat) :
    let parts := pagePieces pos dist len
    let kept := completed slot pos dist parts
    kept.sum ≤ len ∧ kept.length ≤ parts.length := by
  induction len using Nat.strongRecOn generalizing pos with
  | ind len ih =>
    dsimp only
    rw [pagePieces]
    split
    · rename_i positive
      obtain ⟨nonempty, short, _⟩ := piece_bounds (p := pos) (d := dist) positive
      have tail := ih (len-pieceLength pos dist len) (by omega)
        (pos+pieceLength pos dist len)
      rw [completed]
      split
      · simp only [List.sum_cons, List.length_cons]
        omega
      · simp
    · simp [completed]

end RegScript.RVPagedMatch

import RegScript.RV.Match.Advance
import RegScript.ZstdMatch

/-! A source boundary can split a match in the middle of a destination
page. Only a completed destination page or the last short page is due. -/
namespace RegScript.RVPagedMatch
open ZstdMatch (pagePieces pieceLength piece_bounds)

def duePages (visitor size pos : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns =>
    let later := duePages visitor size (pos+n) ns
    if Visit visitor (pos+n) size then pos/2048 :: later else later

theorem duePages_zero (size pos : Nat) (pieces : List Nat) :
    duePages 0 size pos pieces = [] := by
  induction pieces generalizing pos with
  | nil => rfl
  | cons n ns ih => simp [duePages, Visit, ih]

/-- At end of output even a partial page counts as complete. -/
private def completeCount (size pos : Nat) :=
  pos/2048 + if pos = size ∧ pos%2048 ≠ 0 then 1 else 0

private theorem between {visitor size pos dist len : Nat}
    (enabled : visitor ≠ 0) (space : pos+len ≤ size) :
    duePages visitor size pos (pagePieces pos dist len) =
      List.range' (completeCount size pos) (completeCount size (pos+len) - completeCount size pos) := by
  induction len using Nat.strongRecOn generalizing pos with
  | ind len ih =>
    rw [pagePieces]
    split
    · rename_i positive
      let n := pieceLength pos dist len
      obtain ⟨nonempty, fits, inside, _⟩ := piece_bounds (p := pos) (d := dist) positive
      have tail := ih (len-n) (by omega) (pos := pos+n) (by omega)
      rw [show pos+n+(len-n) = pos+len by omega] at tail
      have start : completeCount size pos = pos/2048 := by simp [completeCount, show pos ≠ size by omega]
      have step : completeCount size (pos+n) =
          if Visit visitor (pos+n) size then pos/2048+1 else pos/2048 := by
        simp only [completeCount, Visit]
        split <;> split <;> omega
      have ordered : completeCount size (pos+n) ≤ completeCount size (pos+len) := by
        unfold completeCount
        split <;> split <;> omega
      rw [duePages, tail, start]
      rw [step] at ordered ⊢
      split
      · rename_i hit
        rw [if_pos hit] at ordered
        rw [show completeCount size (pos+len) - pos/2048 =
          completeCount size (pos+len) - (pos/2048+1) + 1 by omega, List.range'_succ]
      · rfl
    · simp [show len = 0 by omega, duePages]

/-- Every destination page completed by this match is due exactly once
in ascending order, independently of the source alignment. -/
theorem duePages_eq {visitor size pos dist len : Nat}
    (enabled : visitor ≠ 0) (space : pos+len ≤ size) :
    duePages visitor size pos (pagePieces pos dist len) =
      List.range' (pos/2048) ((pos+len)/2048 +
        (if 0 < len ∧ pos+len = size ∧ (pos+len)%2048 ≠ 0 then 1 else 0) - pos/2048) := by
  rw [between enabled space]
  by_cases positive : 0 < len
  · simp [completeCount, positive, show pos ≠ size by omega]
  · simp [show len = 0 by omega]

end RegScript.RVPagedMatch

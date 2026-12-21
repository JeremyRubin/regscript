import RegScript.RV.Match.Pages
import RegScript.RV.Match.Prefix

/-! A failed owner check leaves the cursor at the start of the rejected
piece. Earlier visits therefore cover only full destination pages. -/
namespace RegScript.RVPagedMatch
open Zstd ZstdMatch

/-- Truncating the match at the first unavailable source gives exactly
the pieces already copied, without splitting any of them again. -/
theorem completed_prefix {pos dist len : Nat} {slot : Nat → Nat}
    (failed : ¬checkPieces slot pos dist (pagePieces pos dist len)) :
    let kept := completed slot pos dist (pagePieces pos dist len)
    kept.sum < len ∧ pagePieces pos dist kept.sum = kept := by
  induction len using Nat.strongRecOn generalizing pos with
  | ind len ih =>
    by_cases positive : 0 < len
    case neg =>
      rw [pagePieces, dif_neg positive, checkPieces] at failed
      exact False.elim (failed rfl)
    let n := pieceLength pos dist len
    let rest := pagePieces (pos+n) dist (len-n)
    have parts : pagePieces pos dist len = n :: rest := by rw [pagePieces, dif_pos positive]
    rw [parts, checkPieces, Bool.and_eq_true] at failed
    rw [parts, completed]
    split
    · rename_i live
      have nonempty : 0 < n := (piece_bounds positive).1
      let done := completed slot (pos+n) dist rest
      have tail := ih (len-n) (by omega) (pos := pos+n) (fun checked => failed ⟨live,checked⟩)
      change done.sum < len-n ∧ pagePieces (pos+n) dist done.sum = done at tail
      change (n :: done).sum < len ∧ pagePieces pos dist (n :: done).sum = n :: done
      rw [List.sum_cons]
      have clip : pieceLength pos dist (n+done.sum) = n := by
        have : n = pieceLength pos dist len := rfl
        unfold pieceLength at this ⊢
        omega
      refine ⟨by omega, ?_⟩
      rw [pagePieces, dif_pos (by omega), clip]
      simp only [Nat.add_sub_cancel_left, tail.2]
    · exact ⟨positive, by rw [List.sum_nil, pagePieces, dif_neg (by decide)]⟩

theorem due_completed {visitor size pos dist len : Nat} {slot : Nat → Nat}
    (failed : ¬checkPieces slot pos dist (pagePieces pos dist len)) (space : pos+len ≤ size) :
    let kept := completed slot pos dist (pagePieces pos dist len)
    let stop := pos+kept.sum
    stop < pos+len ∧ duePages visitor size pos kept =
      if visitor = 0 then [] else List.range' (pos/2048) (stop/2048 - pos/2048) := by
  intro kept stop
  obtain ⟨bound, parts⟩ : kept.sum < len ∧ pagePieces pos dist kept.sum = kept :=
    completed_prefix failed
  refine ⟨by omega, ?_⟩
  split
  · subst visitor
    exact duePages_zero ..
  · rename_i enabled
    have result := duePages_eq (dist := dist) enabled (show pos+kept.sum ≤ size by omega)
    rw [parts, if_neg (by omega), Nat.add_zero] at result
    exact result

end RegScript.RVPagedMatch

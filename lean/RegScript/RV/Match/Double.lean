import RegScript.RV.Match.Calls
import RegScript.RV.Match.Grow
import RegScript.ZstdReplayPiece

namespace RegScript.RVPagedMatch
open RV64 Zstd FourHNative

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem GrowKept.loop {s t : Registers} (kept : GrowKept s t) : SameLoop s t := by
  intro i v link src count _
  apply kept
  simp only [volatile, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq,
    decide_eq_false_iff_not] at v
  simp
  omega

private theorem cursor_keep (s : Registers) (n : Nat) : SameLoop s (put s 22 n) := by
  intro i _ _ _ other _
  rw [put, if_neg other]

/-- The budget counts remaining memcpy calls. A non-final call doubles
the prefix, buying one fewer power of two in the induction invariant. -/
private theorem remaining {n done budget : Nat} (fits : n ≤ done * 2^(budget+1)) :
    n ≤ (done + min done (n-done)) * 2^budget := by
  rw [Nat.pow_succ, ← Nat.mul_assoc] at fits
  by_cases twice : done ≤ n-done
  · rw [Nat.min_eq_left twice, Nat.add_mul]
    omega
  · have positive : 0 < 2^budget := Nat.two_pow_pos _
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ positive)

private theorem grow {base capacity pos dist dst n k : Nat} {m bytes : RAM}
    {finish : Trace → RAM → Prop} (budget : Nat) {s : Registers} {done : Nat} {tr : Trace}
    (fits : n ≤ 2048) (buffer : base+capacity ≤ 2^64)
    (lower : base ≤ dst) (upper : dst+n ≤ base+capacity)
    (positive : 0 < done) (inside : done ≤ n)
    (period : done < n → dist ∣ done) (enough : n ≤ done * 2^budget)
    (len : s 8 = n) (target : s 20 = dst)
    (step : NextCopy s n dst done k tr)
    (next : ∀ t, SameLoop s t →
      finish (execute rv code (k+14) 194 t) (Physical.filled m bytes pos dist dst n)) :
    Copies base capacity (k+16) finish budget tr (Physical.filled m bytes pos dist dst done) := by
  induction budget generalizing s done tr with
  | zero =>
    have full : done = n := by simp at enough; omega
    rw [NextCopy, if_pos full] at step
    rw [step, full]
    exact .done (next _ (cursor_keep _ _))
  | succ budget ih =>
    by_cases full : done = n
    · rw [NextCopy, if_pos full] at step
      rw [step, full]
      exact .done (next _ (cursor_keep _ _))
    rw [NextCopy, if_neg full] at step
    obtain ⟨args, rfl, link, toPtr, fromPtr, count, size, cursor, kept⟩ := step
    refine issue_copy link (by decide) toPtr fromPtr count (by unfold SafeRanges; omega) ?_
    intro result saved
    have intact := kept.loop.trans saved.loop
    have length := (intact 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans len
    have dest := (intact 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans target
    have mark := (saved 22 (by decide) (by decide)).trans cursor
    have chunk := (saved 21 (by decide) (by decide)).trans (size.trans count)
    have sum : result 22 + result 21 = done+min done (n-done) := by rw [mark, chunk]
    have active := period (by omega)
    rw [Physical.copy_extend _ _ active (Nat.min_le_left _ _)]
    have step' := after_grow result k (done := done+min done (n-done)) (by omega) (by omega) fits (by omega) length dest sum
    refine ih (by omega) (by omega) ?_ (remaining enough) length dest step' ?_
    · intro more
      rw [Nat.min_eq_left (by omega : done ≤ n-done)]
      exact Nat.dvd_add active active
    · exact fun t h => next t (intact.trans h)

/-- The seed initializes at least one byte. Eleven further calls suffice
to fill a fragment of at most 2,048 bytes, even at distance one. -/
theorem seed_copies {s : Registers} {base capacity pos dist dst src n k : Nat}
    {m bytes : RAM} {finish : Trace → RAM → Prop}
    (positive : 0 < dist) (nonempty : 0 < n) (fits : n ≤ 2048)
    (upper : dst+n ≤ base+capacity)
    (safe : SafeRanges base capacity dst src (min dist n))
    (reads : ∀ i < min dist n, m (src+i) = bytes (pos-dist+i))
    (link : s 1 = address 137) (dest : s 10 = dst) (source : s 11 = src)
    (count : s 12 = min dist n) (kept : s 22 = s 12) (len : s 8 = n)
    (distance : s 9 = dist) (toPtr : s 20 = dst)
    (next : ∀ u, SameLoop s u →
      finish (execute rv code (k+14) 194 u) (Physical.filled m bytes pos dist dst n)) :
    Copies base capacity (k+16) finish 12 (.tail 0x12000 s) m := by
  refine issue_copy link (by decide) dest source count safe ?_
  intro result saved
  have length := (saved 8 (by decide) (by decide)).trans len
  have offset := (saved 9 (by decide) (by decide)).trans distance
  have target := (saved 20 (by decide) (by decide)).trans toPtr
  have seed := (saved 22 (by decide) (by decide)).trans (kept.trans count)
  have room := Nat.le_trans upper safe.1
  have step := after_seed result k nonempty fits positive room length offset target seed
  rw [Physical.copy_prefix m bytes (Nat.min_le_left _ _) reads]
  refine grow 11 fits safe.1 safe.2.2.1 upper (by omega) (by omega) ?_
    (by omega) length target step ?_
  · intro more
    rw [Nat.min_eq_left (by omega : dist ≤ n)]
    exact Nat.dvd_refl _
  · exact fun t h => next t (saved.loop.trans h)

end RegScript.RVPagedMatch

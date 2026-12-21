import RegScript.RV.Match.Calls
import RegScript.RV.Match.Ends
import RegScript.ZstdReplayPiece

/-! Fixed-width copies cover a short disjoint match with one write at
each end. The writes can overlap one another. Each individual memcpy
still has disjoint source and destination ranges. -/
namespace RegScript.RVPagedMatch
open RV64 FourHNative

set_option maxRecDepth 8192

private theorem fixed_bounds {dist n : Nat} (small : n ≤ dist ∧ n ≤ 64 ∧ 2 ≤ n) :
    copyResume dist n ≤ 194 ∧ n ≤ 2 * copyWidth dist n := by
  have width : copyWidth dist n = RestrictedC.copyMatch.width n := if_pos small
  constructor
  · unfold copyResume
    repeat' first | decide | split
  · simp only [width, RestrictedC.copyMatch, RestrictedC.MatchProgram.width, List.foldr]
    repeat' first | omega | split

private theorem fixed_ranges {base capacity dst src n w : Nat}
    (safe : SafeRanges base capacity dst src n) (positive : 0 < w) (fits : w ≤ n) :
    SafeRanges base capacity dst src w ∧
    SafeRanges base capacity (dst+(n-w)) (src+(n-w)) w := by
  unfold SafeRanges at *
  omega

private theorem end_loop {s t : Registers}
    (kept : ∀ i, i ≠ 1 → i ≠ 10 → i ≠ 11 → i ≠ 12 → i ≠ 25 → t i = s i) :
    SameLoop s t := by
  intro i saved ra _ _ offset
  simp [volatile] at saved
  exact kept i ra (by omega) (by omega) (by omega) offset

/-- Follow the two links actually set by JALR, allowing arbitrary
caller-saved register contents after each host return. Word 194 sees
the exact completed piece and the original loop state. -/
theorem fixed_copies {s : Registers} {base capacity pos dist dst src n k : Nat}
    {m bytes : RAM} {finish : Trace → RAM → Prop}
    (small : n ≤ dist ∧ n ≤ 64 ∧ 2 ≤ n)
    (safe : SafeRanges base capacity dst src n)
    (reads : ∀ i < n, m (src+i) = bytes (pos-dist+i))
    (link : s 1 = address (copyResume dist n))
    (dest : s 10 = dst) (source : s 11 = src)
    (count : s 12 = copyWidth dist n) (kept : s 22 = s 12)
    (len : s 8 = n) (toPtr : s 20 = dst) (fromPtr : s 21 = src)
    (delta : copyResume dist n = 189 → s 25 = n-2)
    (next : ∀ u, SameLoop s u →
      finish (execute rv code (k+16) 194 u) (Zstd.Physical.filled m bytes pos dist dst n)) :
    Copies base capacity (k+16) finish 12 (.tail 0x12000 s) m := by
  obtain ⟨inside, cover⟩ := fixed_bounds small
  obtain ⟨positive, bound⟩ := copyWidth_bound (dist := dist) (n := n) (by omega) (by omega)
  have fits : copyWidth dist n ≤ n := Nat.le_trans bound (Nat.min_le_right _ _)
  obtain ⟨first, second⟩ := fixed_ranges safe positive fits
  obtain ⟨cap, _, _, dstRoom, _, srcRoom, apart⟩ := safe
  refine @issue_copy s (copyResume dist n) base capacity (k+16) 11 dst src (copyWidth dist n)
    finish m link inside dest source count first ?_
  intro r restored
  have width := (restored 22 (by decide) rfl).trans (kept.trans count)
  have offset := fun h => (restored 25 (by decide) rfl).trans (delta h)
  obtain ⟨t, step, returnLink, toEnd, fromEnd, size, saved⟩ :=
    @end_copy r (k+9) dst src dist n
      ((restored 8 (by decide) rfl).trans len)
      ((restored 20 (by decide) rfl).trans toPtr)
      ((restored 21 (by decide) rfl).trans fromPtr)
      width small (Nat.le_trans dstRoom cap) (Nat.le_trans srcRoom cap) offset
  rw [show k+9+7 = k+16 by omega] at step
  rw [step]
  refine @issue_copy t 194 base capacity (k+16) 10
    (dst+(n-copyWidth dist n)) (src+(n-copyWidth dist n)) (copyWidth dist n)
    finish (copyBytes m src dst (copyWidth dist n)) returnLink (by decide)
    toEnd fromEnd size second ?_
  intro u returned
  rw [Zstd.Physical.copy_ends m bytes small.1 apart fits cover reads]
  exact .done (next u ((restored.loop.trans (end_loop saved)).trans returned.loop))

end RegScript.RVPagedMatch

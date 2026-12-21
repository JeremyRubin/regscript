import RegScript.RV.Match.Fixed
import RegScript.RV.Match.Double

namespace RegScript.RVPagedMatch
open RV64 Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem CopyFrame.loop {r s t : Registers} {f out len : Nat}
    (frame : CopyFrame r f out len s) (same : SameLoop s t) : CopyFrame r f out len t := by
  apply frame.keep
  intro i live
  unfold carried at live
  apply same i <;> simp [volatile] <;> omega

/-- Both implementations fill the same interval and reach the position
update. Up to twelve calls suffice even for a one-byte seed in a full
page. The continuation sees the live loop state after any ABI clobbers. -/
theorem piece_copies {r : Registers} {f out len base capacity pos dist dst src n k : Nat}
    {tr : Trace} {m bytes : RAM} {finish : Trace → RAM → Prop}
    (request : CopyRequest r f out len dst src dist n tr)
    (positive : 0 < dist) (nonempty : 0 < n) (fits : n ≤ 2048)
    (upper : dst+n ≤ base+capacity)
    (safe : SafeRanges base capacity dst src (min dist n))
    (reads : ∀ i < min dist n, m (src+i) = bytes (pos-dist+i))
    (next : ∀ fuel t, k+14 ≤ fuel → CopyFrame r f out len t → t 8 = n → t 9 = dist →
      finish (execute rv code fuel 194 t) (Physical.filled m bytes pos dist dst n)) :
    Copies base capacity (k+16) finish 12 tr m := by
  cases tr <;> try contradiction
  rename_i target args
  obtain ⟨rfl, dest, source, count, link, kept, lenEq, distance,
    toPtr, fromPtr, delta, frame⟩ := request
  have done (fuel : Nat) (ge : k+14 ≤ fuel) (t : Registers) (same : SameLoop args t) :=
    next fuel t ge (frame.loop same)
      ((same 8 rfl (by decide) (by decide) (by decide) (by decide)).trans lenEq)
      ((same 9 rfl (by decide) (by decide) (by decide) (by decide)).trans distance)
  by_cases small : n ≤ dist ∧ n ≤ 64 ∧ 2 ≤ n
  · rw [Nat.min_eq_right small.1] at safe reads
    exact @fixed_copies args base capacity pos dist dst src n k m bytes finish
      small safe reads link dest source count kept lenEq toPtr fromPtr delta
      (done (k+16) (by omega))
  · have width : copyWidth dist n = min dist n := if_neg small
    have resumeAt : copyResume dist n = 137 := if_neg small
    rw [width] at count
    rw [resumeAt] at link
    exact @seed_copies args base capacity pos dist dst src n k m bytes finish
      positive nonempty fits upper safe reads link dest source count kept
      lenEq distance toPtr (done (k+14) (Nat.le_refl _))

end RegScript.RVPagedMatch

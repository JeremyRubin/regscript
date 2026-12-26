import Link.Memory
import RegScript.ZstdCopy

/-! Relate the linked memcpy calls to the shared overlap model.
    A growing copy reads only the already written prefix, whose
    length is a multiple of the match distance. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open FourHNative (nativeSchedule)

noncomputable section

variable {p d k n step w : Nat}

theorem grow_eq (m : RAM) (positive : 0 < d) (_backed : d ≤ p) (period : d ∣ k) (fits : step ≤ k) :
    Link.moveBytes (nativeSchedule.run m p d k) (p+k) p step =
      nativeSchedule.run m p d (k+step) := by
  rw [FourHNative.copy_effect _ _ _ _ positive,FourHNative.copy_effect _ _ _ _ positive]
  let filled := fun n i => if p ≤ i ∧ i < p+n then m (p-d+(i-p)%d) else m i
  change Link.moveBytes (filled k) (p+k) p step = filled (k+step)
  funext i
  simp only [Link.moveBytes,filled]
  split
  · rw [if_pos (by omega),if_pos (by omega)]
    have eq : i-p = (i-(p+k))+k := by omega
    rw [Nat.add_sub_cancel_left,eq,Nat.add_mod _ k,Nat.mod_eq_zero_of_dvd period]
    simp
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem seed_eq (m : RAM) (positive : 0 < d) (_backed : d ≤ p) (short : n ≤ d) :
    Link.moveBytes m p (p-d) n = nativeSchedule.run m p d n :=
  ZstdMatch.lane_step m positive short

theorem ends_eq (m : RAM) (positive : 0 < d) (backed : d ≤ p) (short : n ≤ d)
    (fits : w ≤ n) (covers : n ≤ 2*w) :
    Link.moveBytes (Link.moveBytes m p (p-d) w) (p+(n-w)) (p-d+(n-w)) w =
      nativeSchedule.run m p d n := by
  change ZstdCopy.ends m (p-d) p n w = _
  rw [ZstdCopy.ends_eq m (.inl (by omega)) fits covers,ZstdMatch.lane_step m positive short]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

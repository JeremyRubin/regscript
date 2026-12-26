import Link.Memory
import Zstd.Paged.MatchRoute
import RegScript.ZstdCopy

/-! P2 separates physical slot order from logical history. Only
    the seed uses the selected source. Subsequent writes repeat
    that seed from the start of the destination fragment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {src dst n k step width : Nat}

def period (m : RAM) (dst src dist n : Nat) : RAM :=
  fun i => if dst ≤ i ∧ i < dst+n then m (src+(i-dst)%dist) else m i

def copied (o : Output) (m : RAM) (pos dist n : Nat) :=
  period (preparedRAM o m pos dist) (o.address pos) (o.address (pos-dist)) dist n

theorem period.seed (m : RAM) (dst src : Nat) (short : n ≤ dist) :
    Link.moveBytes m dst src n = period m dst src dist n := by
  funext i
  unfold Link.moveBytes period
  split
  · rw [Nat.mod_eq_of_lt (by omega : i-dst < dist)]
  rfl

theorem period.ends (m : RAM) (short : n ≤ dist) (apart : src+n ≤ dst ∨ dst+n ≤ src)
    (fits : width ≤ n) (cover : n ≤ 2*width) :
    Link.moveBytes (Link.moveBytes m dst src width) (dst+(n-width)) (src+(n-width)) width =
      period m dst src dist n := by
  rw [← period.seed _ _ _ short]
  exact ZstdCopy.ends_eq m apart fits cover

theorem period.extend (m : RAM) (src dst : Nat) (full : dist ∣ k) (fits : step ≤ k) :
    Link.moveBytes (period m dst src dist k) (dst+k) dst step =
      period m dst src dist (k+step) := by
  funext i
  unfold Link.moveBytes period
  split
  · rw [if_pos (by omega),if_pos (by omega)]
    have eq : i-dst = (i-(dst+k))+k := by omega
    rw [Nat.add_sub_cancel_left,eq,Nat.add_mod _ k,Nat.mod_eq_zero_of_dvd full]
    simp
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem copied.outside (o : Output) (m : RAM) (pos dist n i : Nat)
    (away : i < o.address pos ∨ o.address pos+n ≤ i) :
    copied o m pos dist n i = preparedRAM o m pos dist i := by
  rw [copied,period,if_neg (by omega)]

theorem copied.read (o : Output) (m : RAM) (pos dist n i : Nat) (inside : i < n) :
    copied o m pos dist n (o.address pos + i) =
      preparedRAM o m pos dist (o.address (pos-dist) + i%dist) := by
  rw [copied,period,if_pos (by omega),Nat.add_sub_cancel_left]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match

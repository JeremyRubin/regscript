import Zstd.Paged.MatchShort
import Zstd.Paged.MatchSeed

/-! The short-copy threshold is tested after subtracting two.
    Unsigned comparison sends one-byte fragments to the seed path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}
variable {dst src n k width step : Nat}


private theorem lessTwo (n delta : Nat) (neg : delta = 2^64-2) (small : n ≤ 2048)
    (bound : ¬62 < rv.addWord n delta) : rv.addWord n delta = n-2 ∧ 2 ≤ n ∧ n ≤ 64 := by
  change ¬62 < addw n delta at bound
  change addw n delta = _ ∧ _
  unfold addw sx at bound ⊢
  split at bound <;> split <;> omega

private theorem sizeRun (op : Alu) (count : w 8 = n) (threshold : w 24 = 62) :
    let x := op.addWord n (2^64-2)
    runSegment code op 2 (ZstdPC.copy+117) w =
      if 62 < x then .tail (address (ZstdPC.copy+129)) (put w 25 x)
      else .tail (address (ZstdPC.copy+119)) (put w 25 x) := by
  rw [pairCode.size, count,threshold]
  rfl

private theorem Span.choose (h : Span domain dst src dist n) (regs : CopyRegs w w dst dist n)
    (source : w 21 = src) (apart : n ≤ dist)
    (next : Link.AtPC text domain s fuel (ZstdPC.copy+117) w m)
    (x : Nat) (size : runSegment code rv 2 (ZstdPC.copy+117) w =
      if 62 < x then .tail (address (ZstdPC.copy+129)) (put w 25 x)
      else .tail (address (ZstdPC.copy+119)) (put w 25 x))
    (small : ¬62 < x → x = n-2 ∧ 2 ≤ n ∧ n ≤ 64) :
    Link.ThroughMemory text domain (Done domain w (period m dst src dist n)) s := by
  have updated : CopyRegs w (put w 25 x) dst dist n := regs.keep (by
    intro j free; simp at free; simp only [put,free,↓reduceIte])
  by_cases large : 62 < x
  · rw [if_pos large] at size
    exact h.seed updated source (next.then_tail verifier_image (by decide) size)
  rw [if_neg large] at size
  obtain ⟨off,lo,hi⟩ := small large
  exact h.short updated source apart off lo hi (next.then_tail verifier_image (by decide) size)

theorem Span.copy (h : Span domain dst src dist n)
    (count : w 8 = n) (distance : w 9 = dist) (threshold : w 24 = 62)
    (target : w 20 = dst) (source : w 21 = src)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+116) w m) :
    Link.ThroughMemory text domain (Done domain w (period m dst src dist n)) s := by
  have test := pairCode.distance rv w
  rw [distance,count] at test
  have regs : CopyRegs w w dst dist n := ⟨fun _ _ _ _ => rfl,target,distance,count⟩
  by_cases overlap : dist < n
  · rw [if_pos overlap] at test
    exact h.seed regs source (hit.then_tail verifier_image (by decide) test)
  rw [if_neg overlap] at test
  have next := hit.then_tail verifier_image (by decide) test
  exact h.choose regs source (Nat.le_of_not_lt overlap) next _
    (sizeRun rv count threshold) (lessTwo n (2^64-2) rfl h.narrow)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match

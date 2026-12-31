import VerifierFetch
import Zstd.Sequence.RefillShort
import Zstd.Sequence.RefillVerifier

/-! The loop's look runs from +966 to +1011. The longest path takes
    seven iterations of the six-instruction byte loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM} {fuel n base : Nat}

def refillSteps (n : Nat) := if n < 8 then (if n = 0 then 9 else 10+6*n) else 30

theorem refillSteps_le (n : Nat) : refillSteps n ≤ 52 := by
  unfold refillSteps
  split
  · split <;> omega
  decide

theorem zstdRefill (hit : Link.AtPC text domain s fuel (ZstdPC.block+966) u m)
    (limit : u 15 = 63) (count : (u 31+7)/8 = n) (small : u 31 < 2^30)
    (fits : base+n < 2^64) (stack : u 2+88 < 2^64) (slot : Mapped domain 8 (u 2+88))
    (ptr : readLE m 8 (u 2+88) = base) (bytes : Mapped domain n base)
    (ml : Mapped domain 8 (u 2+48)) :
    ∃ v, v 11 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧ v 11 < 2^64 ∧
      v 16 = readLE m 8 (u 2+48) ∧ v 19 = 63 ∧
      (∀ i, i ∉ [5,6,11,13,14,15,16,17,19] → v i = u i) ∧
      Link.AtPC text domain s (fuel+refillSteps n) (ZstdPC.block+1011) v m := by
  obtain ⟨_,left,size,_⟩ := lookCount.values (u := put u 15 (u 31)) small
  change refillCount rv u 11 = u 31+7 at left
  change refillCount rv u 13 = (u 31+7)/8 at size
  have branch := zstd_sequence_refill.count rv u
  dsimp only at branch
  rw [limit,left] at branch
  suffices ∃ v, v 11 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧
      v 16 = readLE m 8 (u 2+48) ∧ RefillKept (refillCount rv u) v ∧
      Link.AtPC text domain s (fuel+refillSteps n) (ZstdPC.block+1011) v m by
    obtain ⟨v,value,table,same,done⟩ := this
    refine ⟨v,value,?_,table,same 19 (by decide),?_,done⟩
    · rw [value]
      have bound := Nat.mul_lt_mul_of_pos_right (read_fits m (min n 8) (base+(n-8)))
        (show 0 < 256^(8-n) from Nat.pow_pos (by decide))
      rw [← Nat.pow_add,show min n 8 + (8-n) = 8 by omega] at bound
      exact bound
    intro i free
    simp at free
    rw [same i (by simp [free])]
    simp only [refillCount,put,free,↓reduceIte]
  by_cases short : n < 8
  · rw [if_pos (by omega)] at branch
    have ready := hit.then_tail verifier_image (by decide) branch
    obtain ⟨v,value,table,same,done⟩ := zstd_sequence_refill.shortRun verifier_image ready
      (size.trans count) (by rw [left,count]) short fits stack slot ptr bytes ml
    rw [Nat.min_eq_left (by omega : n ≤ 8),Nat.sub_eq_zero_of_le (by omega : n ≤ 8),
      Nat.add_zero,refillSteps,if_pos short]
    refine ⟨v,value,table,same,?_⟩
    rw [show fuel+(if n = 0 then 9 else 10+6*n) =
      fuel+4+(if n = 0 then 5 else 6+6*n) by split <;> omega]
    exact done
  rw [if_neg (by omega)] at branch
  have ready := hit.then_tail verifier_image (by decide) branch
  obtain ⟨v,value,table,same,done⟩ := zstd_sequence_refill.wideRun verifier_image ready
    (size.trans count) (by omega) fits stack slot ptr bytes ml
  rw [Nat.min_eq_right (by omega : 8 ≤ n),Nat.sub_eq_zero_of_le (by omega : 8 ≤ n),
    Nat.pow_zero,Nat.mul_one,show base+(n-8) = base+n-8 by omega,refillSteps,if_neg short]
  exact ⟨v,value,table,same,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

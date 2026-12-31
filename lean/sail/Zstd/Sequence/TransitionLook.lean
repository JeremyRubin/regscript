import VerifierFetch
import Zstd.Sequence.TransitionLookShort
import Zstd.Sequence.TransitionLookVerifier

/-! The transition reload runs from +1072 to +1119. The longest path takes
    seven iterations of the six-instruction byte loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM} {fuel n base : Nat}

def transitionLookSteps (n : Nat) := if n < 8 then (if n = 0 then 7 else 11+6*n) else 28

theorem transitionLookSteps_le (n : Nat) : transitionLookSteps n ≤ 53 := by
  unfold transitionLookSteps
  split
  · split <;> omega
  decide

theorem zstdTransitionLook (hit : Link.AtPC text domain s fuel (ZstdPC.block+1072) u m)
    (limit : u 19 = 63) (count : (u 1+7)/8 = n) (small : u 1 < 2^30)
    (fits : base+n < 2^64) (stack : u 2+88 < 2^64) (slot : Mapped domain 8 (u 2+88))
    (ptr : readLE m 8 (u 2+88) = base) (bytes : Mapped domain n base) :
    ∃ v, v 6 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧ v 6 < 2^64 ∧
      (∀ i, i ∉ [6,7,19,23,28,29,30,31] → v i = u i) ∧
      Link.AtPC text domain s (fuel+transitionLookSteps n) (ZstdPC.block+1119) v m := by
  obtain ⟨_,left,size,_⟩ := lookCount.values (u := put u 15 (u 1)) small
  change transitionCount rv u 6 = u 1+7 at left
  change transitionCount rv u 7 = (u 1+7)/8 at size
  have branch := zstd_sequence_transition_look.count rv u
  dsimp only at branch
  rw [limit,left] at branch
  suffices ∃ v, v 6 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧
      TransitionLookKept (transitionCount rv u) v ∧
      Link.AtPC text domain s (fuel+transitionLookSteps n) (ZstdPC.block+1119) v m by
    obtain ⟨v,value,same,done⟩ := this
    refine ⟨v,value,?_,?_,done⟩
    · rw [value]
      have bound := Nat.mul_lt_mul_of_pos_right (read_fits m (min n 8) (base+(n-8)))
        (show 0 < 256^(8-n) from Nat.pow_pos (by decide))
      rw [← Nat.pow_add,show min n 8 + (8-n) = 8 by omega] at bound
      exact bound
    intro i free
    rw [same i free]
    simp at free
    simp only [transitionCount,put,free,↓reduceIte]
  by_cases short : n < 8
  · rw [if_pos (by omega)] at branch
    have ready := hit.then_tail verifier_image (by decide) branch
    obtain ⟨v,value,same,done⟩ := zstd_sequence_transition_look.shortRun verifier_image ready
      (size.trans count) (by rw [left,count]) short fits stack slot ptr bytes
    rw [Nat.min_eq_left (by omega : n ≤ 8),Nat.sub_eq_zero_of_le (by omega : n ≤ 8),
      Nat.add_zero,transitionLookSteps,if_pos short]
    refine ⟨v,value,same,?_⟩
    rw [show fuel+(if n = 0 then 7 else 11+6*n) =
      fuel+3+(if n = 0 then 4 else 8+6*n) by split <;> omega]
    exact done
  rw [if_neg (by omega)] at branch
  have ready := hit.then_tail verifier_image (by decide) branch
  obtain ⟨v,value,same,done⟩ := zstd_sequence_transition_look.wideRun verifier_image ready
    (size.trans count) (by omega) fits stack slot ptr bytes
  rw [Nat.min_eq_right (by omega : 8 ≤ n),Nat.sub_eq_zero_of_le (by omega : 8 ≤ n),
    Nat.pow_zero,Nat.mul_one,show base+(n-8) = base+n-8 by omega,transitionLookSteps,if_neg short]
  exact ⟨v,value,same,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

import VerifierFetch
import Zstd.Sequence.TransitionBudgetVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel ll off ml : Nat}

theorem zstdTransitionBudget (hit : Link.AtPC text domain s fuel (ZstdPC.block+1062) w m)
    (llAddr : w 15+3 < 2^64) (llByte : Mapped domain 1 (w 15+3))
    (llRead : readLE m 1 (w 15+3) = ll)
    (offAddr : w 12+3 < 2^64) (offByte : Mapped domain 1 (w 12+3))
    (offRead : readLE m 1 (w 12+3) = off)
    (mlAddr : w 14+3 < 2^64) (mlByte : Mapped domain 1 (w 14+3))
    (mlRead : readLE m 1 (w 14+3) = ml)
    (llSmall : ll ≤ 9) (offSmall : off ≤ 9) (mlSmall : ml ≤ 9)
    (used : w 7 ≤ 49) (left : w 31 < 2^31) :
    ∃ r, r 5 = ll ∧ r 11 = ll+off+ml ∧ r 16 = ml ∧ r 17 = off ∧
      (∀ i, i ∉ [1,5,7,11,16,17,29] → r i = w i) ∧
      if w 31 < ll+off+ml then
        r 1 = w 1 ∧ r 7 = w 7 ∧ r 29 = w 29 ∧
        Link.AtPC text domain s (fuel+6) (ZstdPC.block+502) r m
      else
        r 1 = w 31 ∧ r 7 = w 7+(ll+off+ml) ∧ r 29 = 58 ∧
        Link.AtPC text domain s (fuel+10)
          (if w 7+(ll+off+ml) < 58 then ZstdPC.block+1100 else ZstdPC.block+1072) r m :=
  zstd_sequence_transition_budget.run verifier_image hit llAddr llByte llRead offAddr offByte
    offRead mlAddr mlByte mlRead llSmall offSmall mlSmall used left

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

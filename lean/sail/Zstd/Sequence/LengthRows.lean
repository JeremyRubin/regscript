import VerifierFetch
import Zstd.Sequence.LengthRowsVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel ll ml work : Nat}

theorem zstdLengthRows (hit : Link.AtPC text domain s fuel (ZstdPC.block+1011) w m)
    (stack : w 2+80 < 2^64) (llSlot : Mapped domain 8 (w 2+72))
    (llState : readLE m 8 (w 2+72) = ll) (mlSlot : Mapped domain 8 (w 2+64))
    (mlState : readLE m 8 (w 2+64) = ml) (llSmall : ll < 512) (mlSmall : ml < 512)
    (llBase : w 9 = work) (mlBase : w 16 = work+3072)
    (fits : work+5120 < 2^64) (table : Mapped domain 5120 work) :
    ∃ r, r 13 = readLE m 1 (work+4*ll+2) ∧ r 14 = work+3072+4*ml ∧ r 15 = work+4*ll ∧
      r 16 = readLE m 1 (work+3072+4*ml+2) ∧
      (∀ i, i ∉ [13,14,15,16] → r i = w i) ∧
      Link.AtPC text domain s (fuel+10) (ZstdPC.block+1021) r m :=
  zstd_sequence_length_rows.run verifier_image hit stack llSlot llState mlSlot mlState
    llSmall mlSmall llBase mlBase fits table

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

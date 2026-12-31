import VerifierFetch
import Zstd.Sequence.OffsetVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel index work : Nat}

theorem zstdOffsetGuard (hit : Link.AtPC text domain s fuel (ZstdPC.block+958) w m)
    (stack : w 2+88 < 2^64) (state : Mapped domain 8 (w 2+80))
    (idx : readLE m 8 (w 2+80) = index) (slot : Mapped domain 8 (w 2+56))
    (ptr : readLE m 8 (w 2+56) = work+2048) (small : index < 256)
    (fits : work+3072 < 2^64) (table : Mapped domain 1024 (work+2048)) :
    ∃ r, r 10 = readLE m 1 (work+2048+4 * index+2) ∧ r 11 = 17 ∧ r 12 = work+2048+4 * index ∧
      (∀ i, i ∉ [10,11,12] → r i = w i) ∧
      Link.AtPC text domain s (fuel+8) (if 17 < r 10 then ZstdPC.block+502 else ZstdPC.block+966) r m :=
  zstd_sequence_offset.run verifier_image hit stack state idx slot ptr small fits table

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

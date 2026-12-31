import VerifierFetch
import Zstd.Sequence.WideLoad
import Zstd.Sequence.WideVerifier

/-! The eight-byte path of the compressed_block reverse reader. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM} {fuel n base : Nat}

theorem wideLook (hit : Link.AtPC text domain s fuel (ZstdPC.block+829) u m)
    (count : u 17 = n) (wide : 8 ≤ n) (fits : base+n < 2^64) (stack : u 2+88 < 2^64)
    (slot : Mapped domain 8 (u 2+88)) (ptr : readLE m 8 (u 2+88) = base)
    (bytes : Mapped domain n base) :
    ∃ v, v 16 = readLE m 8 (base+n-8) ∧
      (∀ i, i ∉ [5,6,7,16,17,28,29,30] → v i = u i) ∧
      Link.AtPC text domain s (fuel+25) (ZstdPC.block+913) v m :=
  zstd_sequence_wide.run verifier_image hit count wide fits stack slot ptr bytes

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

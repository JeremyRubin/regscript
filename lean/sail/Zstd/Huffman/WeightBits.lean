import VerifierFetch
import Zstd.Huffman.WeightBitsRun
import Zstd.Huffman.WeightBitsVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

theorem zstdWeightBits {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM} {fuel log : Nat}
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+106) w m)
    (positive : 0 < w 11) (byte : w 11 < 256) (size : w 13 < 128)
    (fits : w 2+468 < 2^64) (slot : Mapped domain 4 (w 2+468))
    (read : readLE m 4 (w 2+468) = log) (small : log ≤ 6) :
    let left := 8*w 13+(w 11).log2
    ∃ r, r 13 = left ∧ r 14 = 2*log ∧ r 16 = log ∧
      (∀ i, i ∉ [11,12,13,14,16] → r i = w i) ∧ r 12 = left%8 ∧
      Link.AtPC text domain s (fuel+35)
        (if left < 2*log then ZstdPC.block+502 else ZstdPC.block+519) r m :=
  zstd_weight_bits.run verifier_image hit positive byte size fits slot read small

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

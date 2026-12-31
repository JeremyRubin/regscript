import VerifierFetch
import Zstd.Huffman.WeightInitFields
import Zstd.Huffman.WeightInitVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

theorem zstdWeightInit {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
    {fuel base left log : Nat} {input : ByteArray}
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+519) u m)
    (data : u 10 = base) (pos : u 13 = left) (width : u 14 = 2*log)
    (depth : u 16 = log) (shift : u 12 = left%8) (enough : 2*log ≤ left)
    (small : log ≤ 6) (bounds : left ≤ 8 * input.size) (size : input.size < 128)
    (fits : base + input.size < 2^64)
    (bytes : ∀ i, i < input.size → (m (base + i)).toNat = Zstd.byteAt input i)
    (src : Mapped domain input.size base) (stack : u 2+472 < 2^64) :
    ∃ k r, WeightInitial u r input left log ∧ Link.AtPC text domain s k (ZstdPC.block+704) r m :=
  zstd_weight_init.run verifier_image hit data pos width depth shift enough small bounds size
    fits bytes src stack

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

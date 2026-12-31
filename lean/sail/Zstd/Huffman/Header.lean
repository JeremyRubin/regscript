import VerifierFetch
import Zstd.Huffman.HeaderLoad
import Zstd.Huffman.HeaderVerifier
import ZstdBlockVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

theorem zstdCodedHeader {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM} {fuel : Nat}
    (hit : Link.AtPC text domain s fuel ZstdPC.block w m) (h : Input domain w)
    (coded : 1 < kind (byte w m)) (enough : codedWidth (byte w m) ≤ w 12) :
    ∃ t, CodedHeader w t m ∧ Link.AtPC text domain s (fuel+45) (ZstdPC.block+60) t (tagMem w m) :=
  zstd_coded_header.run zstd_block_entry verifier_image hit h coded enough

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

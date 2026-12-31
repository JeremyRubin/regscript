import VerifierFetch
import Zstd.Huffman.StreamsSingleRun
import Zstd.Huffman.StreamsSingleVerifier
import Zstd.Huffman.StreamsPrefixVerifier
import Zstd.Huffman.StreamsMarkerSingleVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

open Verifier

theorem zstdSingle {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {input : ByteArray} {fuel : Nat}
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+213) v m)
    (h : Input domain v m input) (single : v 19 = 0) :
    Result text domain s ZstdPC.block v m
      ((Zstd.startBits input).map (cursor v (setup v m (v 8)) 112 0)) := by
  have ready := zstd_streams_prefix.beginSetup verifier_image h hit
  rw [if_pos single] at ready
  exact zstd_streams_single.run zstd_streams_marker_single zstd_streams_prefix verifier_image h ready

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams

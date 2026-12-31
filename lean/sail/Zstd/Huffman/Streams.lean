import Zstd.Huffman.StreamsSingle
import Zstd.Huffman.StreamsFront
import Zstd.Huffman.StreamsPartVerifier
import Zstd.Huffman.StreamsJumpVerifier

/-! Install the four literal cursors or reject a malformed stream
    before reading the sequence count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

open Verifier

theorem zstdFour {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {input : ByteArray} {fuel : Nat}
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+213) v m)
    (h : Input domain v m input) (four : v 19 ≠ 0) :
    Result text domain s ZstdPC.block v m (fourRAM v m input) :=
  FourCode.run ⟨zstd_streams_prefix,zstd_streams_part,zstd_streams_jump,zstd_streams_end⟩
    verifier_image hit h four

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams

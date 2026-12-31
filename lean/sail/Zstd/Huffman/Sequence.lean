import VerifierFetch
import Zstd.Huffman.SequenceModes
import Zstd.Huffman.SequenceVerifier
import ZstdSequenceVerifier
import ZstdBlockVerifier

/-! Both Huffman and plain literal setup join this sequence parser at
    offset 130. It stops at the first table transfer, the empty command
    list's emit transfer, or the common block rejection path. -/

namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 450000

open Verifier

theorem zstdSequence {domain : Nat → Prop} {s : Cpu} {u v : Registers}
    {a : RAM} {input : ByteArray} {base n fuel : Nat}
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+130) v a)
    (h : Entry domain u v a input base n) :
    Result text domain s ZstdPC.block ZstdPC.emit ZstdPC.table u a input base n (header input n (u 14)) := by
  rw [header.eq h.within]
  have test := zstd_sequence_gate.check rv v
  rw [h.left] at test
  split at test
  · rw [if_pos (by assumption)]
    exact ⟨_,_,a,h.toFixed,.inl rfl,.inl (hit.then_tail verifier_image (by decide) test)⟩
  have live : 0 < input.size := by omega
  rw [if_neg (by omega)]
  obtain ⟨t,regs,path⟩ := readHead zstd_block_sequence verifier_image h
    (hit.then_tail verifier_image (by decide) test) live
  split at path
  · rw [if_pos (by assumption)]
    exact zero zstd_block_sequence verifier_image h regs live path
  rw [if_neg (by assumption)]
  exact many zstd_block_count verifier_image h regs live path

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences

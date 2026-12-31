import ZstdBlockRun
import Zstd.Paged.CodedState

/-! Stop just before the shared sequence-count test. A payload which
    fills the entire input is legal at this point in the decoder. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block


noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem storePayload (op : Alu) (w : Registers) :
    runSegment (loadLinked text 0) op 3 (ZstdPC.block+127) w =
      .write 8 (op.plus (w 2) 96) (w 16)
        (.tail (address (ZstdPC.block+130)) (payload op w)) := rfl

def plainInvalid (u : Registers) (m : RAM) :=
  u 12 < width u m ∨ u 14 < literalCount u m ∨ u 12 < used u m

instance (u : Registers) (m : RAM) : Decidable (plainInvalid u m) := by
  unfold plainInvalid
  infer_instance

theorem plainHeader (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (hit : Link.AtPC text domain s fuel ZstdPC.block u m) (raw : kind (byte u m) ≤ 1) :
    if plainInvalid u m then Coded.Rejected domain u m work pc s
    else ∃ k t, PayloadRegs u m t ∧ Link.AtPC text domain s k (ZstdPC.block+130) t (prepared u m) := by
  split
  · rename_i bad
    unfold plainInvalid at bad
    have fail := zstdBlockOverrun hit ctx.input link raw (by unfold used at *; omega)
    obtain ⟨v,z,keep,no,outside,path⟩ := fail
    exact ⟨_,v,z,keep,no,fun i h _ _ => outside i (by omega),path⟩
  rename_i valid
  unfold plainInvalid at valid
  have enough : used u m ≤ u 12 := by omega
  obtain ⟨r,regs,count,measured⟩ :=
    zstd_block_plain.measure zstd_block_entry verifier_image hit ctx.input raw (by omega)
  obtain ⟨t,kept,len,cost,checked⟩ :=
    zstd_block_plain.payloadRoom verifier_image regs count measured (by omega)
  rw [if_neg (by unfold used at enough; omega)] at checked
  have next := (zstd_block_sequence.take verifier_image ctx.input enough kept len cost checked).1
  refine ⟨fuel+44+5+3,_,next,?_⟩
  apply checked.then_segment verifier_image (k := 3) (by decide)
  have := ctx.input.top
  have := ctx.input.fits 2
  rw [storePayload,kept.stack,kept.data,
    show rv.plus (Block.sp u) 96 = Block.sp u+96 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header

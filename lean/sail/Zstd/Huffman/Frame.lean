import Zstd.Build.Direct

/-! The first block receives the fresh frame from decode. In
    particular there is no saved Huffman tree at offset eight. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

structure CodedFrame (domain : Nat → Prop) (v : Registers) (m : RAM)
    (w u : Registers) (a : RAM) (body : List Byte) : Prop where
  args : Arguments v w ZstdPC.raw
  frame : ReturnFrame v w m (frameRAM v a)
  call : BlockCall v w u a ZstdPC.decode
  input : Block.Input domain u
  layout : LiteralLayout v a body
  origin : a = parsed v w m (sizeField (v 14) ++ body)
  bytes : ∀ i x, body[i]? = some x → (frameRAM v a (u 11 + i)).toNat = x.toNat

theorem CodedFrame.zero (ctx : CodedFrame domain v m w u a body) :
    readLE (frameRAM v a) 4 (u 10+8) = 0 := by
  let f := storeLE (storeLE (recent v a) 8 (inner v+96) (v 10)) 8 (inner v+104) 0
  have eight : readLE f 8 (inner v+104) = 0 := read_store _ _ _ _ (by decide)
  have four : readLE f 4 (inner v+104) = 0 := by
    simp only [readLE] at eight ⊢
    omega
  rw [ctx.call.state,show inner v+96+8 = inner v+104 from rfl]
  refine (read_same _ _ ?_).trans four
  intro i lo hi
  rw [frameRAM,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]

/-- A nested call may write below the block stack. Only the saved
    registers and live bytes of the outer decoder are needed to return. -/
structure Block.Callers (v u : Registers) (m z : RAM) : Prop where
  saved : ∀ i, Block.sp u+744 ≤ i → i < u 2 → z i = Block.saved u m i
  outer : ∀ i, live v i → z i = m i

theorem CodedFrame.callers (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (scratch : Block.Scratch u (frameRAM v a) z) :
    Block.Callers v u (frameRAM v a) z := by
  refine ⟨fun i lo _ => scratch i (.inr lo),?_⟩
  intro i used
  have := h.innerTop
  have := ctx.call.sp
  unfold live at used
  exact scratch.outside ctx.input.space i (.inr (by omega))

theorem CodedFrame.keep {b : RAM} (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (before : Block.Callers v u (frameRAM v a) b)
    (keep : ∀ i, Block.sp u+744 ≤ i → z i = b i) :
    Block.Callers v u (frameRAM v a) z := by
  refine ⟨fun i lo hi => (keep i lo).trans (before.saved i lo hi),?_⟩
  intro i liveByte
  have := ctx.input.top
  have := ctx.call.sp
  have := h.innerTop
  unfold live at liveByte
  exact (keep i (by omega)).trans (before.outer i liveByte)

theorem CodedFrame.returnZero (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (fixed : Block.Fixed u r) (callers : Block.Callers v u (frameRAM v a) z)
    (zero : r 11 = 0) (hit : Link.AtPC text domain s fuel (ZstdPC.block+503) r z) :
    DirectFailure domain v pc s := by
  obtain ⟨b,same,status,back⟩ := zstd_block_return.finish verifier_image ctx.input.toStack
    ctx.call.link hit fixed (by rw [zero]; decide) callers.saved
  obtain ⟨out,kept,result,done⟩ :=
    zstdAfterBlock h link ctx.args ctx.frame ctx.call same callers.outer back
  rw [zero] at status
  rw [blockResult,if_pos status] at result
  exact ⟨_,out,z,kept,result,done⟩

theorem CodedFrame.reject (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (fixed : Block.Fixed u r) (callers : Block.Callers v u (frameRAM v a) z)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+502) r z) :
    DirectFailure domain v pc s := by
  have pop := hit.then_tail verifier_image (by decide) (zstd_block_return.reject _ _)
  exact ctx.returnZero h link (fixed.keep (Preserved.put_reg _ 11 _ rfl)) callers rfl pop

theorem CodedFrame.first {b : Byte} {tail : List Byte}
    (ctx : CodedFrame domain v m w u a (b::tail)) :
    Block.byte u (frameRAM v a) = b.toNat := by
  rw [Block.byte,readLE]
  exact ctx.bytes 0 b rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

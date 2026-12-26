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
  args : Arguments v w 6551
  frame : ReturnFrame v w m (frameRAM v a)
  call : BlockCall v w u a 6589
  input : Block.Input domain u
  layout : LiteralLayout v a body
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

theorem CodedFrame.returnZero (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (fixed : Block.Fixed u r) (scratch : Block.Scratch u (frameRAM v a) z)
    (zero : r 11 = 0) (hit : Link.AtPC text domain s fuel (6833+503) r z) :
    DirectFailure domain v pc s := by
  obtain ⟨b,same,status,back⟩ := zstd_block_return.finish verifier_image ctx.input.toStack
    ctx.call.link hit fixed (by rw [zero]; decide) (fun i lo _ => scratch i (.inr lo))
  have keep (i : Nat) (used : live v i) : z i = frameRAM v a i := by
    have := h.innerTop
    have := ctx.call.sp
    unfold live at used
    exact scratch.outside ctx.input.space i (.inr (by omega))
  obtain ⟨out,kept,result,done⟩ :=
    zstdAfterBlock h link ctx.args ctx.frame ctx.call same keep back
  rw [zero] at status
  rw [blockResult,if_pos status] at result
  exact ⟨_,out,z,kept,result,done⟩

theorem CodedFrame.reject (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (fixed : Block.Fixed u r) (scratch : Block.Scratch u (frameRAM v a) z)
    (hit : Link.AtPC text domain s fuel (6833+502) r z) :
    DirectFailure domain v pc s := by
  have pop := hit.then_tail verifier_image (by decide) (zstd_block_return.reject _ _)
  exact ctx.returnZero h link (fixed.keep (Preserved.put_reg _ 11 _ rfl)) scratch rfl pop

theorem CodedFrame.first {b : Byte} {tail : List Byte}
    (ctx : CodedFrame domain v m w u a (b::tail)) :
    Block.byte u (frameRAM v a) = b.toNat := by
  rw [Block.byte,readLE]
  exact ctx.bytes 0 b rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

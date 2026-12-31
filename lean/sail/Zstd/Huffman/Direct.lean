import Zstd.Huffman.Inspect
import Zstd.Huffman.Header
import Zstd.Huffman.Sizes
import Zstd.Huffman.Weight

/-! A resident block starts with a fresh tree. The size checks
    precede even the check for a missing previous tree. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}


theorem CodedFrame.state (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (scratch : Block.Scratch u (frameRAM v a) z) :
    u 10+8 < 2^64 ∧ Mapped domain 12 (u 10) ∧ readLE z 8 (u 10) = v 10 ∧
      readLE z 4 (u 10+8) = 0 := by
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have := ctx.call.sp
  have := ctx.call.state
  refine ⟨by omega,fun i lo hi => h.localStack i (by omega) (by omega),?_,?_⟩
  · refine (read_same _ _ ?_).trans (ctx.call.state.symm ▸ frameRAM.work h.toEntry a)
    exact fun i lo _ => scratch.outside ctx.input.space i (.inr (by omega))
  refine (read_same _ _ ?_).trans ctx.zero
  exact fun i lo _ => scratch.outside ctx.input.space i (.inr (by omega))

theorem CodedFrame.sizes (ctx : CodedFrame domain v m w u a body)
    (hit : Link.AtPC text domain s fuel ZstdPC.block u (frameRAM v a))
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (coded : 1 < Block.kind (Block.byte u (frameRAM v a))) :
    let mem := frameRAM v a
    if u 12 < Block.codedWidth (Block.byte u mem) then DirectFailure domain v pc s
    else if Block.decodedSize u mem = 0 ∨ u 14 < Block.decodedSize u mem ∨
        Block.codedLeft u mem < Block.encodedSize u mem then DirectFailure domain v pc s
    else if Block.kind (Block.byte u mem) = 2 then
      ∃ r k, Block.CodedSizes u r mem ∧ Link.AtPC text domain s k (ZstdPC.block+79) r (Block.codedRAM u mem)
    else DirectFailure domain v pc s := by
  dsimp only
  split
  · next short =>
    exact ctx.truncated hit h link (by rw [Block.headerBytes,if_pos coded]; exact short)
  next enough =>
  have room := Nat.le_of_not_gt enough
  obtain ⟨t,hdr,start⟩ := Block.zstdCodedHeader hit ctx.input coded room
  have checked := Block.zstdSizes start ctx.input hdr room
  split at checked
  · next bad =>
    rw [if_pos bad]
    obtain ⟨r,fixed,fail⟩ := checked
    exact ctx.reject h link fixed (ctx.callers h (Block.codedCountRAM.scratch _ _)) fail
  next good =>
  rw [if_neg good]
  obtain ⟨r,sizes,next⟩ := checked
  split at next
  · next fresh => rw [if_pos fresh]; exact ⟨r,_,sizes,next⟩
  next reuse =>
  rw [if_neg reuse]
  have scratch := Block.codedRAM.scratch u (frameRAM v a)
  obtain ⟨fits,mapped,_,zero⟩ := ctx.state h scratch
  have pop := Block.zstdNoTree next (by rw [sizes.state]; exact fits)
    (by rw [sizes.state]; exact fun i lo hi => mapped i (by omega) (by omega))
    (by rw [sizes.state]; exact zero)
  exact ctx.returnZero h link (sizes.toFixed.keep (Preserved.put_reg _ 11 _ rfl))
    (ctx.callers h scratch) rfl pop

theorem zstdDirectReuse {first : Byte} {tail : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail)) (reuse : first.toNat%4 = 3) :
    Link.ThroughFills text domain (DirectFailure domain v pc) s := by
  apply (zstdInspectBody entry ram link h).map
  intro back result
  split at result
  case isFalse => exact result
  obtain ⟨w,u,a,k,ctx,hit⟩ := result
  have tag : Block.kind (Block.byte u (frameRAM v a)) = 3 := by
    rw [ctx.first,Block.kind,reuse]
  have done := ctx.sizes hit h.toDirectEntry link (by omega)
  dsimp only at done
  split at done
  · exact done
  split at done
  · exact done
  rw [if_neg (by omega)] at done
  exact done


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

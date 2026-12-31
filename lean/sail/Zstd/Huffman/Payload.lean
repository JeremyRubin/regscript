import Zstd.Huffman.Direct
import Zstd.Huffman.Nibbles

/-! The declared literal payload bounds both representations of
    the weight list. No load may borrow a byte from the sequences. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

  {header : Nat}

namespace Block

theorem CodedSizes.extent (sizes : CodedSizes u t a) (live : 0 < t 23) :
    u 11 ≤ t 12 ∧ t 12 + t 23 ≤ u 11+u 12 := by
  have available := sizes.available
  rw [sizes.size] at live
  rw [sizes.data,sizes.size]
  unfold codedData
  unfold codedLeft at available
  omega

theorem WeightHeader.layout (input : Input domain u) (sizes : CodedSizes u t a)
    (desc : WeightHeader t r header (v 10)) (live : 0 < t 23) (small : header < 256) :
    Nibbles.Layout domain r (header-127) := by
  obtain ⟨lo,hi⟩ := sizes.extent live
  have := input.range
  have := input.apart
  have := input.fits 2
  have := input.top
  have := (desc.fixed sizes.toFixed).stack
  have := desc.data
  have := desc.remaining
  refine ⟨by omega,?_,by omega,?_,by omega⟩
  · exact fun i l h => input.mapped i (by omega) (by omega)
  exact fun i l h => input.source i (by omega) (by omega)

theorem Nibbles.State.fixed {n : Nat} (state : Nibbles.State t r n n)
    (prev : Fixed u t) : Fixed u r := by
  refine ⟨(state.keep 2 (by decide)).trans prev.stack,?_⟩
  intro i quiet other free
  refine (state.keep i ?_).trans (prev.kept i quiet other free)
  simp [volatile] at quiet
  simp [slots] at free
  simp
  omega

theorem Nibbles.unpack.scratch {n : Nat} (fixed : Fixed u t)
    (scratch : Scratch u m a) (small : n ≤ 256) : Scratch u m (unpack t a n) := by
  have := fixed.stack
  intro i away
  exact (outside _ _ _ _ (by omega)).trans (scratch i away)

end Block

theorem CodedFrame.weight (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (sizes : Block.CodedSizes u t (frameRAM v a))
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+79) t (Block.codedRAM u (frameRAM v a)))
    (live : 0 < t 23)
    (tag : readLE (Block.codedRAM u (frameRAM v a)) 1 (t 12) = header) :
    ∃ r, Block.WeightHeader t r header (v 10) ∧ Link.AtPC text domain s (fuel+6)
      (if header < 128 then ZstdPC.block+85 else ZstdPC.block+281) r (Block.codedRAM u (frameRAM v a)) := by
  obtain ⟨fits,base,ptr,_⟩ := ctx.state h (Block.codedRAM.scratch _ _)
  obtain ⟨lo,hi⟩ := sizes.extent live
  have := ctx.input.range
  rw [← sizes.state] at fits base ptr
  exact Block.zstdWeightHeader hit live (by omega)
    (fun i l r => ctx.input.source i (by omega) (by omega)) (by omega)
    (fun i l r => base i l (by omega)) tag ptr

theorem CodedFrame.packed (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (sizes : Block.CodedSizes u t (frameRAM v a)) (live : 0 < t 23)
    (desc : Block.WeightHeader t r header (v 10)) (high : 128 ≤ header) (small : header < 256)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+281) r (Block.codedRAM u (frameRAM v a))) :
    let n := header-127
    let mem := Block.codedRAM u (frameRAM v a)
    if r 23 < (n+1)/2 then DirectFailure domain v pc s
    else ∃ j k, Block.Nibbles.State r j n n ∧ Block.Fixed u j ∧
      Block.Scratch u (frameRAM v a) (Block.Nibbles.unpack r mem n) ∧
      Link.AtPC text domain s k (ZstdPC.block+303) j (Block.Nibbles.unpack r mem n) := by
  have done := Block.zstdNibbles hit desc.byte high small
    (desc.layout ctx.input sizes live small)
  have fixed := desc.fixed sizes.toFixed
  have scratch := Block.codedRAM.scratch u (frameRAM v a)
  unfold Block.Nibbles.Result at done
  dsimp only at done ⊢
  split at done
  · next short =>
    rw [if_pos short]
    obtain ⟨j,_,_,_,kept,fail⟩ := done
    have safe : Block.Fixed u j := by
      refine ⟨(kept 2 (by decide)).trans fixed.stack,?_⟩
      intro i quiet other free
      refine (kept i ?_).trans (fixed.kept i quiet other free)
      simp [volatile] at quiet
      simp [Block.slots] at free
      simp
      omega
    exact ctx.reject h link safe (ctx.callers h scratch) fail
  next enough =>
  rw [if_neg enough]
  obtain ⟨j,state,_,_,atLoop⟩ := done
  exact ⟨j,_,state,state.fixed fixed,Block.Nibbles.unpack.scratch fixed scratch (by omega),atLoop⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

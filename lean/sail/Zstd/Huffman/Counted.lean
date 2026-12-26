import Zstd.Huffman.Histogram
import Zstd.Huffman.Payload

/-! The bytes installed by the nibble loop supply the weight list
    to the histogram. Both weight encodings share the return path. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

  {j : Registers} {header n : Nat} {ws : List Nat}

namespace Block

def Nibbles.values (r : Registers) (m : RAM) (n : Nat) :=
  (List.range n).map (weight m (r 22))

theorem Nibbles.State.histogram (input : Input domain u) (sizes : CodedSizes u t a)
    (desc : WeightHeader t r header (v 10)) (live : 0 < t 23)
    (space : v 10+5120 < 2^64) (positive : 0 < n) (small : n ≤ 255)
    (enough : (n+1)/2 ≤ r 23) (state : Nibbles.State r j n n) :
    Histogram.Input domain j (Nibbles.unpack r m n) (Nibbles.values r m n) := by
  have := input.fits 2
  have := input.top
  have len : (Nibbles.values r m n).length = n := by simp [Nibbles.values]
  have stack := (desc.fixed sizes.toFixed).stack
  have same := state.keep 2 (by decide)
  refine ⟨state.limit.trans len.symm,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact fun i lo hi => input.mapped i (by omega) (by omega)
  · exact fun i lo hi => input.mapped i (by omega) (by omega)
  · intro i x value
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp value
    rw [same,Nibbles.unpack.read _ _ (show i < n by omega)]
    simpa only [Nibbles.values,List.getElem_map,List.getElem_range] using eq
  · rw [state.bytes,state.keep 23 (by decide)]
    exact enough
  · obtain ⟨lo,hi⟩ := sizes.extent live
    have := input.range
    rw [state.keep 22 (by decide),state.keep 23 (by decide),desc.data,desc.remaining]
    omega
  rw [state.keep 20 (by decide),desc.workspace]
  exact space

theorem Histogram.Base.fixed (base : Histogram.Base t r) (prev : Fixed u t) : Fixed u r := by
  refine ⟨(base.keep 2 (by decide)).trans prev.stack,?_⟩
  intro i quiet other free
  refine (base.keep i ?_).trans (prev.kept i quiet other free)
  simp [volatile] at quiet
  simp [slots] at free
  simp
  omega

theorem Histogram.Stable.scratch (stable : Histogram.Stable t a z)
    (fixed : Fixed u t) (prev : Scratch u m a) : Scratch u m z := by
  have := fixed.stack
  intro i away
  exact (stable i (by omega)).trans (prev i away)

end Block

open Classical in
theorem CodedFrame.counted (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (fixed : Block.Fixed u t) (scratch : Block.Scratch u (frameRAM v a) z)
    (result : Block.Histogram.Result text domain s 6833 t z ws) :
    if Block.Histogram.valid ws then
      ∃ r b k, Block.Histogram.Base t r ∧ Block.Histogram.Bins t z b ws ∧
        r 16 = Block.Histogram.sum ws ∧ Block.Fixed u r ∧ Block.Scratch u (frameRAM v a) b ∧
        Link.AtPC text domain s k (6833+339) r b
    else DirectFailure domain v pc s := by
  obtain ⟨k,r,b,base,stable,checked⟩ := result
  have kept := base.fixed fixed
  have unchanged := stable.scratch fixed scratch
  split
  · next ok =>
    rw [if_pos ok] at checked
    exact ⟨r,b,k,base,checked.1,checked.2.1,kept,unchanged,checked.2.2⟩
  next bad =>
    rw [if_neg bad] at checked
    exact ctx.reject h link kept unchanged checked


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

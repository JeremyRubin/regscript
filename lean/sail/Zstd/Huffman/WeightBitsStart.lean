import Zstd.Huffman.WeightBits
import Zstd.Huffman.FseReadState

/-! The marker read after building the weight table starts the
    reverse stream. Both FSE states must fit before either is read. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 160000

variable {domain : Nat → Prop} {s : Cpu} {w t v : Registers} {a b : RAM}
  {rest : ByteArray} {table : Zstd.Table} {fuel : Nat}

theorem WeightStream.start (stream : WeightStream t v rest) :
    Zstd.startBits rest = some (8*v 13+(v 11).log2) := by
  have inside : rest.size-1 < rest.size := by have := stream.live; omega
  have marker := stream.marker
  rw [Zstd.byteAt,getElem?_pos rest (rest.size-1) inside] at marker
  change v 11 = rest[rest.size-1].toNat at marker
  have nonzero : rest[rest.size-1] ≠ 0 := by
    intro zero
    rw [zero] at marker
    have := stream.positive
    change v 11 = 0 at marker
    omega
  simp only [Zstd.startBits,getElem?_pos rest (rest.size-1) inside,guard,if_pos nonzero,
    bind,Option.bind_some,stream.before,marker]
  rfl

theorem WeightStream.bits (stream : WeightStream t v rest)
    (h : Input domain w) (kept : WeightKept w t a v b)
    (ready : WeightTable w t a b table rest) (small : t 21 < 128)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+106) v b) :
    ∃ left r, Zstd.startBits rest = some left ∧ WeightKept w t a r b ∧
      r 10 = t 22+t 21-rest.size ∧ r 13 = left ∧ r 14 = 2*table.log ∧ r 16 = table.log ∧
      r 12 = left%8 ∧ Link.AtPC text domain s (fuel+35)
        (if left < 2*table.log then ZstdPC.block+502 else ZstdPC.block+519) r b := by
  have := h.top
  have := h.fits 2
  have := kept.stack
  have := ready.short
  have := stream.before
  obtain ⟨r,left,width,log,same,shift,path⟩ := zstdWeightBits hit stream.positive stream.byte
    (by omega) (by omega) (fun i lo hi => h.mapped i (by omega) (by omega))
    (log := table.log) (by rw [kept.stack]; exact ready.depth) ready.small
  refine ⟨_,r,stream.start,kept.keep ?_,(same 10 (by decide)).trans stream.data,left,width,log,shift,path⟩
  intro i quiet
  simp [volatile] at quiet
  exact same i (by simp; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

import Zstd.Paged.FastMemory

/-! The inlined literal copy left its count in the upper half of the
    stack word. The frame still points at the same installed page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Fast

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open FourHNative (nativeSchedule)
open ZstdMatch (pagePieces copyPieces)

variable {domain : Nat → Prop} {o : Output} {m a z initial bytes : RAM} {s : Cpu}
  {w v u : Registers} {pos lit len dist stack fuel : Nat} {input output : Zstd.Bytes}

structure ReadyMatch (domain : Nat → Prop) (o : Output) (w : Registers) (m initial : RAM)
    (pos lit len dist : Nat) (input : Zstd.Bytes) : Prop where
  span : Span o pos lit len dist
  layout : o.Layout domain
  visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc
  top : o.base+131072 < 2^64
  record : w 2+40 ≤ o.ptr
  buffer : w 2+40 ≤ o.base
  tape : w 2+40 ≤ o.start
  spill : Mapped domain 8 (w 2+32)
  ptr : w 8 = o.ptr
  dst : w 12 = o.address pos
  literals : w 22 = lit
  distance : w 23 = dist
  length : w 21 = len
  count : readLE m 8 (w 2+32) = lit * 2^32
  stored : o.Stored m
  here : o.At m pos
  owners : o.Owners m ((pos+2047)/2048)
  size : input.size = pos+lit
  bytes : o.Buffer m initial (Zstd.memory input) (pos+lit)

theorem ReadyMatch.copy (h : ReadyMatch domain o w m initial pos lit len dist input) :
    Block.CopyMatch.Input domain w (o.address pos+lit) dist len := by
  have := h.buffer
  have := h.top
  have := h.layout.recordTop
  have := h.ptr
  have := h.literals
  have := h.span.range
  have := h.span.source
  have := h.span.room
  have := h.span.positive
  refine ⟨by omega,h.spill,by rw [h.dst,h.literals],h.distance,h.length,h.span.positive,
    ?_,h.span.live,by omega,by omega,by omega,by omega,?_,.inl (by omega)⟩
  · unfold Output.address Output.page
    omega
  intro i lo hi
  exact h.layout.buffer i (by omega) (by omega)

theorem ReadyMatch.recordBytes (h : ReadyMatch domain o w m initial pos lit len dist input)
    (i : Nat) (lo : o.ptr ≤ i) (hi : i < o.ptr+184) :
    matched o m (w 2) pos lit len dist i = m i := by
  have := h.record
  have := h.layout.recordBuffer
  have := h.span.range
  exact matched.keep h.span (by omega) (by omega)

theorem ReadyMatch.fragment (h : ReadyMatch domain o w m initial pos lit len dist input) :
    Fragment domain o (matched o m (w 2) pos lit len dist) pos (lit+len) := by
  have := h.span.room
  have := h.span.live
  refine ⟨h.layout,?_,?_,?_,by omega,h.span.size,by omega,h.visit⟩
  · apply h.stored.same (fun i l b _ _ => h.recordBytes i l b)
    intro i lo hi
    have := h.tape
    have := h.span.range
    have := h.layout.bufferTape
    exact matched.keep h.span (by omega) (by omega)
  · exact (read_same _ _ fun i l b => h.recordBytes i (by omega) (by omega)).trans h.here.position
  exact (read_same _ _ fun i l b => h.recordBytes i (by omega) (by omega)).trans
    (h.here.current h.span.mid)

theorem ReadyMatch.installed (h : ReadyMatch domain o w m initial pos lit len dist input) :
    o.Owners (matched o m (w 2) pos lit len dist) (pos/2048+1) := by
  rw [← show (pos+2047)/2048 = pos/2048+1 by have := h.span.mid; omega]
  exact h.owners.same fun i lo hi => h.recordBytes i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast

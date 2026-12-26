import Zstd.Paged.Area
import Zstd.Paged.FastDone
import Zstd.Huffman.IterLiterals
import Zstd.Sequence.LiteralBytes
import Zstd.Sequence.LiteralRun

/-! Dispatch reads the current-page pointer at offset 152. It is
    installed already because a local copy starts strictly inside
    a page. The raw source may point at the end for an empty copy. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Fast

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open FourHNative (nativeSchedule)
open ZstdMatch (pagePieces copyPieces)

variable {domain : Nat → Prop} {o : Output} {m a z initial bytes : RAM} {s : Cpu}
  {w v u : Registers} {pos lit len dist stack fuel : Nat} {input output : Zstd.Bytes}
variable {work lo hi src tag : Nat} {p rest : Pending} {data buf : ByteArray}

structure Start (domain : Nat → Prop) (o : Output) (w : Registers)
    (m initial : RAM) (work lo hi lit len dist : Nat) (p : Pending) (input : Zstd.Bytes) :
    Prop where
  area : Area domain o (w 2) (w 18) work lo hi
  history : o.History m initial (Zstd.memory input) input.size
  stored : p.Stored domain (w 2) (w 18) work lo hi m
  span : Span o input.size lit len dist
  fits : lit ≤ p.count
  ptr : w 8 = o.ptr
  available : w 24 = p.count
  literals : w 22 = lit
  length : w 21 = len
  distance : w 23 = dist
  offset : w 10 = input.size%2048
  field : w 12 = 152
  page : w 20 = 4096
  width : w 25 = 64

theorem Start.dispatch (h : Start domain o w m initial work lo hi lit len dist p input) :
    Block.CopyDispatchInput domain w m (o.page (input.size/2048)) (input.size%2048) lit := by
  have := h.area.record
  have := h.area.state
  have := h.area.layout.recordTop
  have := h.area.top
  have := h.span.room
  have := h.span.range
  unfold Output.address at this
  refine ⟨h.offset,h.literals,by omega,by omega,?_,?_,?_,by omega,by omega,?_⟩
  · rw [h.ptr,h.field]; omega
  · rw [h.ptr,h.field]; exact fun i l b => h.area.layout.record i (by omega) (by omega)
  · rw [h.ptr,h.field]; exact h.history.atPos.current h.span.mid
  exact fun i l b => h.area.stack i l (by omega)

theorem Start.raw (h : Start domain o w m initial work lo hi lit len dist
    (.plain tag src data) input) :
    Block.LiteralSpan domain w m (o.page (input.size/2048)) (input.size%2048) lit src tag := by
  have a : Pending.Plain (w 2) lo hi tag src m data := h.stored
  have fits : lit ≤ data.size := h.fits
  have count : w 24 = data.size := h.available
  have := a.start
  have := a.small
  have stop := a.stop
  unfold Literal.span at stop
  have := h.area.record
  have := h.area.state
  have := h.area.input
  have := h.area.endPtr
  have := h.area.buffer
  have := h.area.top
  have := h.area.srcBuffer
  have lower : o.base ≤ o.page (input.size/2048) := Nat.le_add_right _ _
  have range := h.span.range
  have := h.span.source
  unfold Output.address at range
  have bound : src + (if tag = 0 then lit else 1) ≤ hi := by split at stop <;> split <;> omega
  refine ⟨h.dispatch,fun i l b => h.area.stack i l (by omega),by omega,by omega,by omega,
    a.plain,a.kind,a.pointer,by omega,?_,by omega,?_,?_,by omega,by omega⟩
  · exact fun i l b => h.area.mapped i (by omega) (by omega)
  · exact fun i l b => h.area.layout.buffer i (by omega) (by omega)
  intro raw
  rw [if_pos raw] at bound
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast

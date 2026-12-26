import Zstd.Paged.FastInline

/-! An inline literal write changes the buffer before advance updates
    the position and ownership fields. Its bytes are already readable
    by the immediately following match. -/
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

theorem Start.ready (h : Start domain o w m initial work lo hi lit len dist p input)
    (hold : Block.CopyMatch.Held w v) (distance : v 23 = w 23)
    (away : Spill (w 2) (o.address input.size) lit m a)
    (count : readLE a 8 (w 2+32) = lit * 2^32)
    (dst : v 12 = o.address input.size) (app : Emit.Appended .empty buf a (o.address input.size) lit) :
    ReadyMatch domain o v a initial input.size lit len dist (input ++ buf.data) := by
  have stack := hold 2 (by decide) rfl (by decide)
  have := h.area.state
  have := h.area.record
  have := h.area.buffer
  have := h.area.tape
  have := h.span.range
  have lower : o.base ≤ o.address input.size := by unfold Output.address Output.page; omega
  have record (i : Nat) (l : o.ptr ≤ i) (b : i < o.ptr+184) : a i = m i :=
    away i (by omega) (by omega) (by omega) (by omega)
  have stored : o.Stored a := by
    have := h.area.layout.bufferTape
    exact h.history.stored.same (fun i l b _ _ => record i l b)
      (fun i l b => away i (by omega) (by omega) (by omega) (by omega))
  have atPos : o.At a input.size := by
    have := o.slot_lt (input.size/2048)
    refine ⟨(read_same _ _ fun i l b => record i (by omega) (by omega)).trans
      h.history.atPos.position,fun mid => (read_same _ _ fun i l b =>
        record i (by omega) (by omega)).trans (h.history.atPos.current mid),?_⟩
    intro mid
    refine (read_same _ _ ?_).trans (h.history.atPos.owned mid)
    unfold Output.owner
    exact fun i l b => record i (by omega) (by omega)
  refine ⟨h.span,h.area.layout,h.area.visit,h.area.top,by omega,by omega,by omega,
    fun i l b => h.area.stack i (by omega) (by omega),
    (hold 8 (by decide) rfl (by decide)).trans h.ptr,dst,
    (hold 22 (by decide) rfl (by decide)).trans h.literals,distance.trans h.distance,
    (hold 21 (by decide) rfl (by decide)).trans h.length,by rw [stack,count],stored,atPos,
    h.history.owners.same (fun i l b => record i (by omega) (by omega)),?_,?_⟩
  · have len : buf.size = lit := by simpa using app.size
    rw [Array.size_append,show buf.data.size = lit from len]
  have := h.span.room
  refine h.history.buffer.append (by omega) ?_ ?_ ?_
  · intro i lt
    rw [Zstd.memory,Zstd.memory,Array.getElem?_append_left lt]
  · exact fun i l b out => away i (by omega) (by omega) (by omega) out
  intro i lt
  have eq := app.bytes i lt
  simp only [ByteArray.size_empty,Nat.zero_add] at eq
  change buf.data[i]? = _ at eq
  rw [Zstd.memory,Array.getElem?_append_right (by omega),Nat.add_sub_cancel_left,eq]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast

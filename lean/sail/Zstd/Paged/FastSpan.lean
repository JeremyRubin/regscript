import Zstd.Paged.ReplayWire
import Zstd.Sequence.CopyMatch

/-! In the page-local case the position remains unchanged while
    literals and matches are copied. No slot replacement is needed. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Fast

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open FourHNative (nativeSchedule)
open ZstdMatch (pagePieces copyPieces)

variable {domain : Nat → Prop} {o : Output} {m a z initial bytes : RAM} {s : Cpu}
  {w v u : Registers} {pos lit len dist stack fuel : Nat} {input output : Zstd.Bytes}

structure Span (o : Output) (pos lit len dist : Nat) : Prop where
  mid : pos%2048 ≠ 0
  room : pos%2048+lit+len ≤ 2048
  source : dist ≤ pos%2048+lit
  positive : 0 < dist
  live : 0 < len
  size : pos+(lit+len) ≤ o.size

theorem Span.range (h : Span o pos lit len dist) :
    o.base ≤ o.address pos + lit - dist ∧ o.address pos + lit + len ≤ o.base+131072 := by
  have := h.source
  have := h.room
  have := o.slot_lt (pos/2048)
  unfold Output.address Output.page
  omega

theorem Span.fields (h : Span o pos lit len dist) :
    (pos+lit)%2048+len ≤ 2048 ∧ (pos+lit-dist)%2048+len ≤ 2048 ∧ dist ≤ pos+lit ∧
    o.address (pos+lit) = o.address pos + lit ∧
    o.address (pos+lit-dist) = o.address pos + lit - dist ∧
    Zstd.available o.slot (pos+lit) dist ∧ pagePieces (pos+lit) dist len = [len] := by
  obtain ⟨_,dst,src,_,back,_,pieces⟩ :=
    ZstdCopy.local_page h.mid h.room h.source h.positive h.live
  have := h.source
  have := h.room
  have := h.live
  refine ⟨by omega,by omega,back,?_,?_,?_,pieces⟩
  · rw [Output.address,dst,Output.address]; omega
  · rw [Output.address,src,Output.address]; omega
  rw [Zstd.available,Zstd.live_iff,src,dst]
  exact fun i lo hi => by omega

theorem Span.wire (h : Span o pos lit len dist) (size : input.size = pos+lit) :
    ∃ output, Zstd.wireCopy (some o.slot) input dist len = some output ∧
      output.size = pos+(lit+len) ∧
      (∀ i, i < pos+lit+len → ZstdCopy.copy (Zstd.memory input) (pos+lit) dist len i =
        Zstd.memory output i) := by
  obtain ⟨_,_,backed,_,_,valid,pieces⟩ := h.fields
  have := h.source
  have := h.room
  have guard : Zstd.guarded (some o.slot) input dist len :=
    ⟨h.positive,by omega,fun _ => ⟨by omega,by omega⟩⟩
  have check : Zstd.checkPieces o.slot input.size dist (pagePieces input.size dist len) := by
    rw [size,pieces,Zstd.checkPieces,valid,Zstd.checkPieces]
    rfl
  obtain ⟨output,answer,total,_⟩ := Zstd.wire_replay o.slot (fun _ => 0) input guard check
  have same := Zstd.wire_bytes answer
  rw [size,pieces,copyPieces,copyPieces] at same
  exact ⟨output,answer,by omega,same⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast

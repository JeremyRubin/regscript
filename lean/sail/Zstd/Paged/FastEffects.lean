import Zstd.Paged.FastBuffer
import Zstd.Paged.RouteMemory

/-! Local copies leave the plan untouched because the source page
    is the destination page. This applies to every last-use entry. -/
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
variable {frame : Nat} {step : ZstdBounds.Sequence}
open Route

theorem Spill.changes (same : Spill stack (o.address pos) lit m a)
    (h : Span o pos lit len dist) : Changes stack o m a := by
  have := h.range
  have lower : o.base ≤ o.address pos := by unfold Output.address Output.page; omega
  exact fun i _ low spill desc _ _ out _ => same i low spill desc (by omega)

def finalRAM (o : Output) (a : RAM) (stack pos lit len dist : Nat) :=
  o.after (matched o a stack pos lit len dist) pos (lit+len)

theorem Span.changes (h : Span o pos lit len dist) :
    MatchChanges stack o a (finalRAM o a stack pos lit len dist) := by
  have := h.range
  intro i _ spill field _ out _
  unfold finalRAM Output.after
  rw [store_outside _ _ _ _ _ field,matched.keep h spill (by omega)]

theorem Span.written (h : Span o pos step.literals step.length step.distance)
    (area : Area domain o stack frame work lo hi)
    (same : Spill stack (o.address pos) step.literals m a) :
    Written o m (finalRAM o a stack pos step.literals step.length step.distance) pos step := by
  intro enabled i valid
  have localPage : Route.Local pos step.literals step.length step.distance :=
    ⟨h.mid,h.room,h.source⟩
  unfold Route.Local at localPage
  simp only [Zstd.Native.record,if_pos localPage]
  have := area.state
  have := area.record
  have := area.last enabled
  have sep := area.layout.bufferLast enabled
  unfold Output.lastBytes at sep
  have := h.range
  have lower : o.base ≤ o.address pos := by unfold Output.address Output.page; omega
  apply read_same
  intro j l b
  unfold finalRAM Output.after
  rw [store_outside _ _ _ _ _ (by omega),matched.keep h (by omega) (by omega)]
  exact same j (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast

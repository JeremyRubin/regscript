import Zstd.Paged.RouteZero
import Zstd.Paged.RouteMemory
import Zstd.Paged.Drain

/-! At the slow match entry, literals have already been reported.
    They never update a source page's last use. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}
variable {step : ZstdBounds.Sequence}
variable {r u : Registers} {pages : List Delivery}

structure Before (domain : Nat → Prop) (o : Output) (w r : Registers) (m a initial : RAM)
    (work lo hi : Nat) (p : Pending) (old : Zstd.Bytes) (step : ZstdBounds.Sequence)
    (data : ByteArray) (rest : Pending) (pages : List Delivery) : Prop where
  kept : Restores w r
  outside : Changes (w 2) o m a
  prior : o.last ≠ 0 → ∀ i, i*2048 < o.size →
    readLE a 2 (o.last+2 * i) = readLE m 2 (o.last+2 * i)
  take : p.take step.literals = some (data,rest)
  size : (old ++ data.data).size = old.size+step.literals
  pending : rest.Stored domain (w 2) (w 18) work lo hi a
  hist : o.History a initial (Zstd.memory (old ++ data.data)) (old ++ data.data).size
  trace : o.stream (Zstd.memory old) old.size ++ pages =
    o.stream (Zstd.memory (old ++ data.data)) (old ++ data.data).size

theorem Input.empty (h : Input domain o w m initial work lo hi p old step)
    (zero : step.literals = 0) :
    ∃ rest, Before domain o w w m m initial work lo hi p old step .empty rest [] := by
  obtain ⟨q,take,next⟩ := h.stored.zero
  refine ⟨q,fun _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ => rfl,
    by rw [zero,take],?_,next,?_,?_⟩
  · simp [zero]
  · simpa using h.history
  simp

theorem Input.outside (h : Input domain o w m initial work lo hi p old step)
    (stack : t 2 = w 2) (desc : t 12 = w 2+96) (same : Literal.Outside t o m a) :
    Changes (w 2) o m a ∧ (o.last ≠ 0 → ∀ i, i*2048 < o.size →
      readLE a 2 (o.last+2 * i) = readLE m 2 (o.last+2 * i)) := by
  unfold Literal.Outside Emit.sp at same
  rw [stack,desc] at same
  refine ⟨fun i nest _ _ ptr pos owner buf _ => same i nest (by omega) pos owner buf,?_⟩
  intro enabled i valid
  have := h.area.state
  have := h.area.record
  have := h.area.last enabled
  have sep := h.area.layout.bufferLast enabled
  unfold Output.lastBytes at sep
  exact read_same _ _ fun j l b => same j (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Before.record (h : Before domain o w r m a initial work lo hi p old step data rest pages)
    (slow : ¬Local old.size step.literals step.length step.distance)
    (recorded : Match.Recorded o a z (old ++ data.data).size step.distance step.length) :
    Written o m z old.size step := by
  intro enabled i valid
  unfold Local at slow
  rw [recorded enabled i valid,h.prior enabled i valid,h.size]
  simp only [Zstd.Native.record,if_neg slow]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route

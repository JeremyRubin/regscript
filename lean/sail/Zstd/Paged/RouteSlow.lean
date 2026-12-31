import Zstd.Paged.RouteMatch

/-! A zero-length request bypasses the literal call. Otherwise no
    match executes until the emitter has successfully returned. -/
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

theorem Input.slow (h : Input domain o w m initial work lo hi p old step)
    (slow : ¬Local old.size step.literals step.length step.distance)
    (hit : Link.AtPC text domain s k (ZstdPC.block+1195) w m) :
    ThroughPages domain o.visit o.arg (Effect domain o w m initial work lo hi p old step) s := by
  have := h.area.state
  have := h.area.record
  have := h.area.layout.recordTop
  have start := Route.literals hit (by omega)
  rw [h.literals] at start
  split at start
  · rename_i zero
    obtain ⟨q,ready⟩ := h.empty zero
    exact ready.finish h slow start
  obtain ⟨t,keep,link,state,ptr,desc,count,go⟩ := start
  have stack := keep 2 (by decide) rfl
  have req : Drain.Request domain o t m initial work lo hi p old (ZstdPC.block+1202) :=
    ⟨by rw [stack,state]; exact h.area,by rw [stack,state]; exact h.stored,h.history,
      by rw [count]; exact h.fits,by rw [count]; have := h.size; omega,
      restoredFits go keep h.regs,link,ptr.trans h.ptr,by rw [desc,stack]⟩
  apply (req.emit go).bind
  rintro back ds ⟨fuel,r,a,restore,path,same,answer⟩
  have kept : Restores w r := fun i ne quiet => (restore i quiet).trans (keep i ne quiet)
  obtain ⟨away,prior⟩ := h.outside stack desc same
  have exit := afterLiterals path
  rw [count,stack,state] at answer
  cases literal : p.take step.literals with
  | none =>
    rw [literal] at answer
    have bad : r 10 = 0 := answer
    rw [if_pos bad] at exit
    refine .done ⟨r,a,fun i ne quiet _ => kept i ne quiet,away,?_⟩
    simp only [run,literal,bind,Option.bind_none]
    exact ⟨_,exit⟩
  | some pair =>
    obtain ⟨b,q⟩ := pair
    rw [literal] at answer
    obtain ⟨ok,size,hist,trace,pending⟩ := answer
    rw [if_neg (by omega)] at exit
    have before : Before domain o w r m a initial work lo hi p old step b q ds :=
      ⟨kept,away,prior,literal,size,pending,hist,trace⟩
    exact before.finish h slow exit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route

import Zstd.Paged.RouteSlow
import Zstd.Paged.FastRun

/-! The zero distance test is local to the inline copy. A nonlocal
    zero can run the literal emitter before the paged match rejects.
    Neither case reaches the countdown. -/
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

theorem Input.select (h : Input domain o w m initial work lo hi p old step)
    (keep : ∀ i, i ∉ [10,11,12,13] → t i = w i)
    (hit : Link.AtPC text domain s k pc t m) :
    Input domain o t m initial work lo hi p old step := by
  have stack := keep 2 (by decide)
  have state := keep 18 (by decide)
  exact ⟨Route.fits hit (fun i high => by rw [keep i (by simp; omega)]; exact h.regs i),
    by rw [stack,state]; exact h.area,h.history,by rw [stack,state]; exact h.stored,
    h.fits,h.live,h.bound,h.size,(keep 8 (by decide)).trans h.ptr,
    (keep 24 (by decide)).trans h.available,(keep 22 (by decide)).trans h.literals,
    (keep 21 (by decide)).trans h.length,(keep 23 (by decide)).trans h.distance,
    (keep 20 (by decide)).trans h.page,(keep 25 (by decide)).trans h.width⟩

theorem effect (same : ∀ i, i ∉ [10,11,12,13] → t i = w i)
    (done : Effect domain o t m initial work lo hi p old step s pages) :
    Effect domain o w m initial work lo hi p old step s pages := by
  obtain ⟨r,a,hold,out,res⟩ := done
  rw [same 2 (by decide)] at out res
  rw [same 18 (by decide)] at res
  refine ⟨r,a,?_,out,res⟩
  intro i ne quiet free
  rw [hold i ne quiet free]
  simp [volatile] at quiet
  exact same i (by simp; omega)

theorem execute (exec : Block.IterRuns) : Runs := by
  intro domain o w m initial work lo hi p old step s k h hit
  obtain ⟨fuel,t,keep,result⟩ := Route.select hit h.area.layout h.history.stored
    h.history.atPos h.ptr h.area.paged (by rw [h.literals,h.length]; exact h.size)
  rw [h.literals,h.length,h.distance] at result
  suffices ThroughPages domain o.visit o.arg
      (Effect domain o t m initial work lo hi p old step) s from
    this.map (fun _ _ => effect keep)
  split at result
  · rename_i localPage
    obtain ⟨off,_,field,go⟩ := result
    split at go
    · rename_i bad
      refine .done ⟨t,m,fun _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ => rfl,?_⟩
      rw [zero o p old bad]
      exact ⟨_,go⟩
    rename_i positive
    have req := h.select keep go
    have start : Fast.Start domain o t m initial work lo hi
        step.literals step.length step.distance p old :=
      ⟨req.area,req.history,req.stored,
        ⟨localPage.1,localPage.2.1,localPage.2.2,Nat.pos_of_ne_zero positive,req.live,
          by rw [← Nat.add_assoc]; exact req.size⟩,
        req.fits,req.ptr,req.available,req.literals,req.length,req.distance,off,field,
        req.page,req.width⟩
    exact start.run exec go
  rename_i slow
  exact (h.select keep result).slow slow result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route

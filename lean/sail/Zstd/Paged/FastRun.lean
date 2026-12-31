import Zstd.Paged.FastEffects

/-! Compose the inline dispatch, match copy and single advance.
    Return the same observation as the two-call paged route. -/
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
variable {step : ZstdBounds.Sequence}
open Route

theorem Start.run (h : Start domain o w m initial work lo hi
    step.literals step.length step.distance p input)
    (exec : Block.IterRuns) (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w m) :
    ThroughPages domain o.visit o.arg (Effect domain o w m initial work lo hi p input step) s := by
  apply ThroughPages.memory (h.inlineCopy exec hit)
  rintro back ⟨k,t,a,hold,distEq,same,count,result⟩
  cases literal : p.take step.literals with
  | none =>
    rw [literal] at result
    refine .done ⟨t,a,hold,same.changes h.span,?_⟩
    simp only [Route.run,literal,bind,Option.bind_none]
    exact ⟨k,result⟩
  | some pair =>
    obtain ⟨b,q⟩ := pair
    rw [literal] at result
    obtain ⟨dst,app,pending,go⟩ := result
    have ready := h.ready hold distEq same count dst app
    apply (ready.finish go).map
    intro r pages answer
    have stack := hold 2 (by decide) rfl (by decide)
    unfold Answer at answer
    rw [stack] at answer
    obtain ⟨v,made,keep,resume,wire,size,hist,events⟩ := answer
    let z := finalRAM o a (w 2) input.size step.literals step.length step.distance
    have next : MatchChanges (w 2) o a z := h.span.changes
    refine ⟨v,z,fun i ne quiet free => (keep i ne quiet free).trans (hold i ne quiet free),
      (same.changes h.span).after next,?_⟩
    simp only [Route.run,literal,bind,Option.bind_some,wire,pure]
    exact ⟨resume,by rw [size,Nat.add_assoc],next.pending h.area pending,hist,
      by rw [priorStream o input b]; exact events,h.span.written h.area same⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast

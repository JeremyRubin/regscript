import Zstd.Sequence.FinishTrailingCall
import Zstd.Sequence.EmitBytes

/-! The final command can leave raw or repeated literals. Once the
backward cursor is empty, emit them after all existing output and
compare the new position with the public request. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {v w u t b e : Registers} {m a z : RAM}
  {pc fuel pos left n src tag : Nat}

private theorem Trailing.destination (trail : Trailing domain v u z pos n src tag)
    (ctx : DirectFirst domain v m w u t a) (h : DirectEntry domain v)
    (call : Block.FinalCall u e n) :
    Emit.Destination domain e (v 13+pos) := by
  have := h.top
  have := h.innerTop
  have := ctx.input.top
  have := ctx.call.sp
  have := trail.above
  refine ⟨by rw [call.count]; exact trail.room,by rw [call.count]; exact trail.dest,?_,?_⟩
  · rw [call.stack]; omega
  rw [call.literals]; omega

theorem DirectFirst.finishTrailing (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (fixed : Block.Fixed u b) (mem : ReturnBytes v u (frameRAM v a) z)
    (frame : b 18 = u 10) (output : b 8 = u 13) (bits : b 31 = left)
    (trail : Trailing domain v u z pos n src tag)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) b z) :
    Link.ThroughMemory text domain (TrailingResult domain v z pc left pos n src tag) s := by
  by_cases consumed : left = 0
  · rw [consumed] at bits ⊢
    have := h.small
    have := trail.size
    obtain ⟨r,call,entry⟩ := Block.zstdFinalEmit hit ctx.input.toStack fixed bits
      frame output trail.count (by omega)
    have resident := trail.resident ctx h region call entry
    have dest := trail.destination ctx h call
    have := ctx.call.output
    have := h.top
    have := h.innerTop
    have := ctx.call.sp
    have := ctx.input.top
    have := trail.source
    have := trail.above
    have := call.output
    have source : r 2 ≤ src := by rw [call.stack]; omega
    have run := Emit.zstdEmit entry resident call.link (by rw [call.count]; exact trail.bytes)
      source (.inr (by omega)) (by rw [call.count]; exact trail.bound) dest
      (by rw [call.count]; exact trail.apart)
    apply run.map
    rintro back ⟨k,b',same,status,returned⟩
    refine ctx.afterTrailing h link mem trail.above (call.toFixed.keep same) status ?_ ?_ ?_ returned
    · have position := resident.position (.inr (by omega))
      rw [call.output,call.count] at position
      exact position
    · intro i stack position descriptor outside
      apply resident.outside i
      · rw [call.stack]; exact stack
      · rw [call.output]; exact position
      · rw [call.literals]; exact descriptor
      rw [call.count]; exact outside
    intro i inside
    exact resident.read dest source (.inr (by omega)) i (by rw [call.count]; exact inside)
  exact .done (ctx.rejectTrailing h link fixed mem bits consumed hit)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

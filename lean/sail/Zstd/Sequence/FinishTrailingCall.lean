import Zstd.Sequence.FinishTrailingState

/-! A residual-bit failure precedes the call. On success the emitter
may update the output position and literal descriptor. Neither touches
the spill area or the public decoder's saved output size. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t b e : Registers} {m a z out : RAM}
  {pc fuel pos left n src tag : Nat}

theorem Trailing.resident (trail : Trailing domain v u z pos n src tag)
    (ctx : DirectFirst domain v m w u t a) (h : DirectEntry domain v)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (call : Block.FinalCall u e n) (hit : Link.AtPC text domain s fuel ZstdPC.emit e z) :
    Emit.Resident domain e z (v 13) src tag pos := by
  have := h.top
  have := h.innerTop
  have := h.fits 2
  have := h.small
  have := trail.size
  have := region.room
  have := ctx.call.sp
  have := ctx.call.output
  have := ctx.input.top
  have := call.stack
  have := call.output
  have := call.literals
  refine ⟨call.regs ctx.input.toStack hit,by omega,?_,?_,?_,by omega,by omega,?_,?_,trail.plain,
    ?_,?_,?_,?_,?_,?_⟩
  · unfold Emit.sp
    exact fun i lo hi => region.stack i (by omega) (by omega)
  · exact fun i lo hi => h.mapped i (by omega) (by omega)
  · exact fun i lo hi => ctx.input.mapped i (by omega) (by omega)
  · rw [call.count]; exact trail.positive
  · rw [call.count]; omega
  · rw [call.output]; exact trail.tape
  · rw [call.output]; exact trail.base
  · rw [call.output]; exact trail.position
  · rw [call.literals]; exact trail.kind
  · rw [call.literals]; exact trail.ptr
  rw [call.literals,call.count]; exact trail.count

theorem DirectFirst.rejectTrailing (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (fixed : Block.Fixed u b) (mem : ReturnBytes v u (frameRAM v a) z)
    (bits : b 31 = left) (extra : left ≠ 0)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) b z) :
    TrailingResult domain v z pc left pos n src tag s := by
  obtain ⟨_,same,zero,back⟩ := Block.zstdFinalReject hit ctx.input.toStack ctx.call.link
    fixed mem.spills (by omega)
  obtain ⟨r,preserved,result,done⟩ :=
    zstdAfterBlock h link ctx.args ctx.frame ctx.call same mem.outer back
  refine ⟨_,r,z,preserved,?_,fun _ _ _ => rfl,fun empty => (extra empty).elim,done⟩
  rw [result,blockResult,if_pos zero,if_neg (by simp [extra])]

theorem DirectFirst.afterTrailing (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (mem : ReturnBytes v u (frameRAM v a) z) (above : v 2 ≤ v 13)
    (fixed : Block.Fixed u b) (one : b 10 = 1)
    (position : readLE out 4 (u 13+8) = pos+n)
    (keep : ∀ i, Block.sp u ≤ i → (i < u 13+8 ∨ u 13+12 ≤ i) →
      (i < Block.sp u+96 ∨ Block.sp u+112 ≤ i) →
      (i < v 13+pos ∨ v 13+pos+n ≤ i) → out i = z i)
    (suffix : ∀ i, i < n → out (v 13+pos + i) = z (src + if tag = 0 then i else 0))
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+250) b out) :
    TrailingResult domain v z pc 0 pos n src tag s := by
  have := h.top
  have := h.innerTop
  have := ctx.call.sp
  have := ctx.call.output
  have := ctx.input.top
  have saved : ReturnBytes v u (frameRAM v a) out := by
    constructor
    · intro i lo hi
      exact (keep i (by omega) (by omega) (by omega) (by omega)).trans (mem.spills i lo hi)
    intro i needed
    refine Eq.trans ?_ (mem.outer i needed)
    unfold live at needed
    exact keep i (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_,same,status,back⟩ := Block.zstdFinalAfterEmit hit ctx.input.toStack ctx.call.link
    fixed saved.spills
  obtain ⟨r,preserved,result,done⟩ :=
    zstdAfterBlock h link ctx.args ctx.frame ctx.call same saved.outer back
  refine ⟨_,r,out,preserved,?_,?_,fun _ => suffix,done⟩
  · rw [ctx.call.output,show stack v+8+8 = stack v+16 from rfl] at position
    rw [result,blockResult,status,one,if_neg (by decide : ¬(1:Nat) = 0),position]
    by_cases full : pos+n = v 14 <;> simp [full]
  intro i hi away
  exact keep i (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

import Zstd.Sequence.Final
import Zstd.Sequence.Failure

/-! A terminal command with no remaining literals still passes through
the empty emit call. Only a fully consumed stream and an exact output
position yield one at the public decoder's return address. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {v w u t b : Registers} {m a z : RAM}
  {pc fuel pos left : Nat}

theorem DirectFirst.finishCommand (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (fixed : Block.Fixed u b) (mem : ReturnBytes v u (frameRAM v a) z)
    (frame : b 18 = u 10) (output : b 8 = u 13) (bits : b 31 = left)
    (empty : readLE z 4 (Block.sp u+108) = 0) (position : readLE z 4 (u 13+8) = pos)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) b z) :
    ∃ k r z', Preserved v r ∧ r 10 = (if left = 0 ∧ pos = v 14 then 1 else 0) ∧
      (∀ i, v 2 ≤ i → z' i = z i) ∧ Link.AtPC text domain s k pc r z' := by
  by_cases consumed : left = 0
  · have := region.room
    have := h.innerTop
    have := h.top
    have := ctx.call.sp
    have := ctx.input.top
    obtain ⟨localRegs,out,same,one,keep,back⟩ :=
      Block.zstdFinalEmpty hit ctx.input.toStack ctx.call.link fixed mem.spills
        (bits.trans consumed) frame output empty (by omega)
        (fun i lo hi => region.stack i (by omega) (by omega))
    have liveBytes (i : Nat) (needed : live v i) : out i = frameRAM v a i := by
      refine (keep i (.inr ?_)).trans (mem.outer i needed)
      unfold live at needed
      omega
    have read : readLE out 4 (stack v+16) = pos := by
      rw [ctx.call.output,show stack v+8+8 = stack v+16 from rfl] at position
      exact (read_same 4 _ (fun i lo hi => keep i (.inr (by omega)))).trans position
    obtain ⟨r,preserved,result,done⟩ :=
      zstdAfterBlock h link ctx.args ctx.frame ctx.call same liveBytes back
    refine ⟨_,r,out,preserved,?_,fun i lo => keep i (.inr (by omega)),done⟩
    rw [result,blockResult,one,if_neg (by decide : ¬(1:Nat) = 0),read]
    by_cases exactSize : pos = v 14 <;> simp [consumed,exactSize]
  obtain ⟨localRegs,same,zero,back⟩ :=
    Block.zstdFinalReject hit ctx.input.toStack ctx.call.link fixed mem.spills (by omega)
  obtain ⟨r,preserved,result,done⟩ :=
    zstdAfterBlock h link ctx.args ctx.frame ctx.call same mem.outer back
  refine ⟨_,r,z,preserved,?_,fun _ _ => rfl,done⟩
  rw [result,blockResult,if_pos zero,if_neg (by simp [consumed])]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

import Zstd.Sequence.Copied

/-! The literal and match routines use only the output range and
    their own low stack slots. Preserve both decoder frames, the
    resident descriptor and the cursor for the next instruction. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v w t u r : Registers} {z m a : RAM} {cmd : CommandView}
  {f : RunForm} {n tag : Nat} {data : List Byte} {q : SequenceStart}

structure MatchSlots (v u : Registers) (m z : RAM) (left literals : Nat) : Prop where
  saved : ReturnBytes v u m z
  leftBits : readLE z 8 (Block.sp u+40) = left
  remaining : readLE z 4 (Block.sp u+108) = literals
  position : readLE z 4 (u 13+8) = 0
  callback : readLE z 8 (u 13+160) = 0

theorem DirectFirst.matchSlots (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (above : v 2 ≤ v 13)
    (ok : Block.CopyBounds n (v 14) cmd)
    (regs : Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd)
    (mem : Block.CopySlots domain v u (frameRAM v a) z q n cmd)
    (span : Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag) :
    MatchSlots v u (frameRAM v a) (matchRAM v r z f tag cmd) cmd.left (n-cmd.literals) := by
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.output
  have := regs.stack
  have := h.innerTop
  have := h.top
  have unchanged (i : Nat) (lo : Block.sp u+40 ≤ i)
      (hi : i < Block.sp u+96 ∨ Block.sp u+112 ≤ i) (endPos : i < v 2) :
      matchRAM v r z f tag cmd i = z i := by
    rw [matchRAM.keep _ _ _ _ _ ok.distance i (by omega) (by omega)]
    exact span.outside i (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i lo hi
    rw [unchanged _ (by omega) (by omega) (by omega),mem.saved.spills i lo hi]
  · intro i used
    have inside := used
    unfold live at inside
    rw [unchanged _ (by omega) (by omega) (by omega),mem.saved.outer i used]
  · exact (read_same _ _ (fun i lo hi => unchanged i (by omega) (by omega) (by omega))).trans mem.left
  · have count := span.remaining (by rw [regs.stack,regs.available,mem.count])
    rw [regs.available,regs.stack] at count
    refine Eq.trans (read_same _ _ ?_) count
    intro i lo hi
    exact matchRAM.keep _ _ _ _ _ ok.distance i (by omega) (by omega)
  · exact (read_same _ _ (fun i lo hi => unchanged i (by omega) (by omega) (by omega))).trans
      mem.out.position
  exact (read_same _ _ (fun i lo hi => unchanged i (by omega) (by omega) (by omega))).trans
    mem.out.callback

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

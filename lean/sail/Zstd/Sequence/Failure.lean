import Zstd.Sequence.Tables
import Zstd.Sequence.LoopFrame

/-! A failed sequence table may already have written the log or consumed
    a symbol. The public rejection proof needs only the block's spills
    and the live bytes in the two outer decoder frames. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure ReturnBytes (v u : Registers) (m z : RAM) : Prop where
  spills : ∀ i, Block.sp u+744 ≤ i → i < u 2 → z i = Block.saved u m i
  outer : ∀ i, live v i → z i = m i

variable {domain : Nat → Prop} {v w u t r : Registers} {m a z : RAM}
  {s : Cpu} {pc fuel : Nat}

theorem DirectFirst.returnBytes (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (above : v 2 ≤ v 10)
    (stable : Block.Stable u (frameRAM v a) (v 10) z) :
    ReturnBytes v u (frameRAM v a) z := by
  have := h.innerTop
  have := h.top
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  constructor
  · intro i lo hi
    exact (stable i (.inr (by omega)) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))).trans
      (Block.tableRAM.scratch u (frameRAM v a) i (.inr lo))
  intro i hi
  unfold live at hi
  exact (stable i (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inl (by omega))).trans
    ((Block.tableRAM.scratch u (frameRAM v a)).outside ctx.input.space i (.inr (by omega)))

theorem LoopFrame.unwindZero (ctx : LoopFrame domain v m w u a)
    (h : DirectEntry domain v) (link : v 1 = address pc) (fixed : Block.Fixed u r)
    (mem : ReturnBytes v u (frameRAM v a) z)
    (zero : r 11 = 0) (hit : Link.AtPC text domain s fuel (ZstdPC.block+503) r z) : DirectFailure domain v pc s := by
  obtain ⟨b,same,status,back⟩ := zstd_block_return.finish verifier_image ctx.input.toStack
    ctx.call.link hit fixed (by rw [zero]; decide) mem.spills
  obtain ⟨out,kept,result,done⟩ :=
    zstdAfterBlock h link ctx.args ctx.frame ctx.call same mem.outer back
  rw [zero] at status
  rw [blockResult,if_pos status] at result
  exact ⟨_,out,z,kept,result,done⟩

theorem LoopFrame.unwind (ctx : LoopFrame domain v m w u a)
    (h : DirectEntry domain v) (link : v 1 = address pc) (fixed : Block.Fixed u r)
    (mem : ReturnBytes v u (frameRAM v a) z)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+502) r z) : DirectFailure domain v pc s := by
  have pop := hit.then_tail verifier_image (by decide) (zstd_block_return.reject _ _)
  exact ctx.unwindZero h link (fixed.keep (Preserved.put_reg _ 11 _ rfl)) mem rfl pop

theorem DirectFirst.unwindZero (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc) (fixed : Block.Fixed u r)
    (mem : ReturnBytes v u (frameRAM v a) z)
    (zero : r 11 = 0) (hit : Link.AtPC text domain s fuel (ZstdPC.block+503) r z) : DirectFailure domain v pc s :=
  ctx.loopFrame.unwindZero h link fixed mem zero hit

theorem DirectFirst.unwind (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc) (fixed : Block.Fixed u r)
    (mem : ReturnBytes v u (frameRAM v a) z)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+502) r z) : DirectFailure domain v pc s :=
  ctx.loopFrame.unwind h link fixed mem hit

theorem DirectFirst.tableFailure (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (failed : Block.TableFailed domain u (frameRAM v a) (v 10) s) :
    DirectFailure domain v pc s := by
  obtain ⟨_,_,_,fixed,stable,hit⟩ := failed
  exact ctx.unwind h link fixed (ctx.returnBytes h above stable) hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

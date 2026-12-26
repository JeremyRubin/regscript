import Zstd.Sequence.Next

/-! The first command can update all three FSE indices, spill the bit
    count and replace the recent distances. It has not yet emitted any
    literals or matches. Preserve the output descriptor and all bytes
    needed to unwind to the public entry point. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxHeartbeats 400000

structure OutputSlots (domain : Nat → Prop) (v u : Registers) (a : RAM) : Prop where
  fits : u 13+24 < 2^64
  mapped : Mapped domain 24 (u 13)
  base : readLE a 8 (u 13) = v 13
  position : readLE a 4 (u 13+8) = 0
  size : readLE a 4 (u 13+12) = v 14
  tape : readLE a 8 (u 13+16) = 0
  callback : readLE a 8 (u 13+160) = 0

theorem Block.commandRAM.outside (u : Registers) (a : RAM) (q : SequenceStart)
    (l o d : Zstd.Entry) (x y i : Nat) (away : i < Block.sp u+64 ∨ Block.sp u+88 ≤ i) :
    Block.commandRAM u a q l o d x y i = a i := by
  unfold Block.commandRAM
  split
  · rfl
  unfold Block.nextRAM Block.transitionRAM
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

variable {domain : Nat → Prop} {v w u t r : Registers} {m a z z' : RAM}
  {q : SequenceStart} {l o d : Zstd.Entry} {x y left : Nat}

theorem DirectFirst.outputSlots (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (above : v 2 ≤ v 10)
    (stable : Block.Stable u (frameRAM v a) (v 10) z)
    (outside : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i →
      z' i = storeLE (Block.commandRAM u (Block.loopRAM u r z q) q l o d x y)
        8 (Block.sp u+40) left i) :
    ReturnBytes v u (frameRAM v a) z' ∧ OutputSlots domain v u z' := by
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  have kept (i : Nat) (lo : Block.sp u+744 ≤ i) (free : i < u 10+24 ∨ u 10+37 ≤ i) :
      z' i = z i := by
    rw [outside i (by omega), store_outside _ _ _ _ _ (by omega),
      Block.commandRAM.outside _ _ _ _ _ _ _ _ i (.inr (by omega)), Block.loopRAM,
      Block.statesRAM.outside _ _ _ _ _ _ i (.inr (by omega)) (.inr (by omega)),
      Block.startRAM.outside _ _ _ i (.inr (by omega)) (.inr (by omega)) (by omega)]
  have saved := ctx.returnBytes h above stable
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i lo hi
    exact (kept i lo (.inl (by omega))).trans (saved.spills i lo hi)
  · intro i used
    have inside := used
    unfold live at inside
    exact (kept i (by omega) (.inr (by omega))).trans (saved.outer i used)
  have descriptor (i : Nat) (lo : stack v+8 ≤ i) (hi : i < stack v+192) :
      z' i = frameRAM v a i := by
    rw [kept i (by omega) (.inr (by omega)),
      stable i (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inl (by omega))]
    exact (Block.tableRAM.scratch _ _).outside ctx.input.space i (.inr (by omega))
  have := ctx.call.output
  refine ⟨by omega, fun i lo hi => h.mapped i (by omega) (by omega),?_,?_,?_,?_,?_⟩
  all_goals rw [ctx.call.output]
  · exact (read_same _ _ (fun i lo hi => descriptor i lo (by omega))).trans ctx.dst
  · exact (read_same _ _ (fun i lo hi => descriptor i (by omega) (by omega))).trans ctx.pos
  · exact (read_same _ _ (fun i lo hi => descriptor i (by omega) (by omega))).trans (ctx.frame.size h)
  · exact (read_same _ _ (fun i lo hi => descriptor i (by omega) (by omega))).trans ctx.tape
  exact (read_same _ _ (fun i lo hi => descriptor i (by omega) (by omega))).trans ctx.callback

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

import Zstd.Paged.LoopState
import Zstd.Sequence.Advance

/-! Consume the match budget and reload the reverse bit count after
    the last possible page callback. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

theorem countdown (h : Space domain u work o initial pc)
    (regs : Iter.After u t work room (stream.count-1) cmd)
    (spill : readLE a 8 (sp u+40) = cmd.left)
    (fits : cmd.step.length ≤ room) (small : room ≤ 16384)
    (hit : Resume domain s (ZstdPC.block+954) t a) :
    ∃ fuel b, LoopRegs u b work (room-cmd.step.length) (Tables.project (Iter.next stream cmd)) ∧
      Link.AtPC text domain s fuel (dest (Iter.next stream cmd).count) b a := by
  have := h.region.input.top
  have := h.region.input.fits 2
  have code : Block.AdvanceCode (loadLinked text 0) ZstdPC.block ZstdPC.advance := zstd_sequence_advance
  have slot : Mapped domain 8 (t 2+40) := by
    rw [regs.stack]
    exact fun i l b => h.region.input.mapped i (by omega) (by omega)
  obtain ⟨b,left,budget,shift,same,step⟩ := code.resume regs.count regs.space regs.matchLen
    (by rw [regs.stack]; omega) slot
    (left := cmd.left) (by rw [regs.stack]; exact spill) fits (by omega)
  change Link.Reaches domain (runSegment Verifier.code rv 4 (ZstdPC.block+954) t) a
    ⟨address (dest (Iter.next stream cmd).count),b,a⟩ at step
  obtain ⟨fuel,go⟩ := hit.then_segment (k := 4) (dest := dest (Iter.next stream cmd).count)
    (v := b) (a := a) (by decide) step
  refine ⟨fuel,b,⟨⟨(same 2 (by decide)).trans regs.stack,?_⟩,
    (same 18 (by decide)).trans regs.frame,(same 8 (by decide)).trans regs.out,
    (same 9 (by decide)).trans regs.base,(same 26 (by decide)).trans regs.count,
    budget,left,shift,(same 20 (by decide)).trans regs.page,
    (same 25 (by decide)).trans regs.width⟩,go⟩
  intro i quiet ne free
  refine Eq.trans ?_ (regs.kept i quiet ne free)
  simp [Block.slots] at free
  simp [volatile] at quiet
  exact same i (by simp; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop

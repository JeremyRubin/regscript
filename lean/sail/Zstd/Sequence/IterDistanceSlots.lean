import Zstd.Sequence.Command
import Zstd.Sequence.RestartSlots

/-! The first command puts the three recent distances in the same
    frame slots that subsequent commands read. The spill and index
    stores are private to the loop, below all resident output bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {v w u j b g : Registers} {m a initial z A : RAM}
  {q : SequenceStart} {hist : Nat × Nat × Nat} {l o d : Zstd.Entry}
  {n room pos src tag x y mb lb spill : Nat}

/-- Before copying, a command has only updated the reverse bit
    counter, the FSE indices and the three recent distances. -/
structure Block.CommandKept (v u : Registers) (z A : RAM) : Prop where
  above : ∀ i, v 2 ≤ i → A i = z i
  literals : ∀ i, Block.sp u+96 ≤ i → i < Block.sp u+188 → A i = z i
  frame : ∀ i, u 10 ≤ i → i < u 10+12 → A i = z i

theorem RestartSlots.historySlots (mem : RestartSlots domain v u m z q hist src tag n pos spill)
    (region : Block.Region domain u initial (v 10)) : Block.HistorySlots domain u z hist := by
  have := region.input.top
  have := region.frame
  have := region.above
  have := region.dest
  exact ⟨⟨by omega,fun i lo hi => region.input.mapped i (by omega) (by omega),mem.state.recent⟩,
    mem.history,by omega,fun i lo hi => region.input.mapped i (by omega) (by omega)⟩

theorem RestartSlots.afterResolve
    (mem : RestartSlots domain v u (frameRAM v a) z q hist src tag n pos spill)
    (ctx : LoopFrame domain v m w u a) (h : DirectEntry domain v)
    (region : Block.Region domain u initial (v 10))
    (bounds : q.Bounds) (size : q.input.size ≤ 131072)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.bits ≤ 9) (ofs : o.bits ≤ 9) (mat : d.bits ≤ 9)
    (record : Block.Resolved domain u b g (Block.commandRAM u z q l o d x y) A
      (Block.commandLeft q l o d x y) (Block.commandHistory q o.symbol x y lb hist)) :
    let cmd := Block.iterCommand q hist l o d x y mb lb
    RestartSlots domain v u (frameRAM v a) A (cmd.next q) cmd.history src tag n pos ∧
      Block.CommandKept v u z A := by
  intro cmd
  have idx := mem.state.commandIndices (x := x) (y := y) region bounds ll off ml lit ofs mat
  have low : Block.commandLeft q l o d x y < 2^64 := by
    have := bounds.remaining
    unfold Block.commandLeft Block.afterFields
    split <;> omega
  obtain ⟨indices,left⟩ := idx.afterHistory (mem.historySlots region).apart low record.outside
  have state := mem.state.afterHistory region indices record.outside
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.call.output
  have := ctx.input.top
  have := h.innerTop
  have := h.top
  have := region.data
  have keep (i : Nat) (localSlot : i < Block.sp u+40 ∨ Block.sp u+88 ≤ i)
      (frame : i < u 10+24 ∨ u 10+36 ≤ i) : A i = z i := by
    rw [record.outside i frame,store_outside _ _ _ _ _ (by omega)]
    exact Block.commandRAM.outside _ _ _ _ _ _ _ _ i (by omega)
  have saved : ReturnBytes v u (frameRAM v a) A := by
    constructor
    · intro i lo hi
      exact (keep i (by omega) (by omega)).trans (mem.saved.spills i lo hi)
    intro i used
    have inside := used
    unfold live at inside
    exact (keep i (by omega) (by omega)).trans (mem.saved.outer i used)
  have out : LoopOutput domain v u A pos := by
    refine ⟨mem.out.fits,mem.out.mapped,(read_same _ _ ?_).trans mem.out.base,
      (read_same _ _ ?_).trans mem.out.position,(read_same _ _ ?_).trans mem.out.size,
      (read_same _ _ ?_).trans mem.out.tape,(read_same _ _ ?_).trans mem.out.callback⟩
    all_goals exact fun i lo hi => keep i (by omega) (by omega)
  have rom : Link.Rodata domain dataAddress rodata A := by
    refine ⟨mem.rom.mapped,?_⟩
    intro i hi
    have := region.below
    have := region.room
    rw [keep _ (by omega) (by omega)]
    exact mem.rom.bytes i hi
  refine ⟨⟨saved,out,state,record.history,left,(read_same _ _ ?_).trans mem.ptr,
    (read_same _ _ ?_).trans mem.kind,(read_same _ _ ?_).trans mem.remaining,
    fun i hi => (keep _ (by omega) (by omega)).trans (mem.input i hi),rom⟩,
    ⟨fun i lo => keep i (by omega) (by omega),
      fun i lo hi => keep i (by omega) (by omega),
      fun i lo hi => keep i (by omega) (by omega)⟩⟩
  all_goals exact fun i lo hi => keep i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

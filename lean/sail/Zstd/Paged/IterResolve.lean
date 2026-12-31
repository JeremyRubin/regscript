import Zstd.Paged.IterState

/-! Offset resolution writes the new recent distances along with
    the reverse bit count and the three next indices. All literal,
    output and table storage stays untouched until dispatch. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Iter

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {u r t j : Registers} {initial z : RAM} {s : Cpu}
  {work fuel room n x y mb lb : Nat} {q : SequenceStart} {recent : Zstd.Recent}
  {l o d : Zstd.Entry} {stream : Zstd.SeqStream} {cmd : Zstd.Command}

theorem Slots.historySlots (mem : Slots domain u work z q recent n)
    (region : Region domain u initial work) : HistorySlots domain u z (distances recent) := by
  have := region.input.top
  have := region.frame
  have := region.above
  have := region.dest
  exact ⟨⟨by omega,fun i lo hi => region.input.mapped i (by omega) (by omega),mem.state.recent⟩,
    mem.history,by omega,fun i lo hi => region.input.mapped i (by omega) (by omega)⟩

theorem Slots.resolve (mem : Slots domain u work z q recent n)
    (region : Region domain u initial work) (bounds : q.Bounds) (size : q.input.size ≤ 131072)
    (positive : 0 < recent.first)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.bits ≤ 9) (ofs : o.bits ≤ 9) (mat : d.bits ≤ 9)
    (allowed : o.symbol ≤ 17) (enough : o.symbol ≤ q.left)
    (extra : ExtraReady u r work room n q o.symbol x y mb lb)
    (keep : TransitionKept r j) (bits : j 31 = commandLeft q l o d x y)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1144) j (commandRAM u z q l o d x y))
    (description : view cmd = iterCommand q (distances recent) l o d x y mb lb) :
    ∃ k b a, Regs u b work room n (q.count-1) cmd ∧
      Slots domain u work a ((view cmd).next q) cmd.recent n ∧
      readLE a 8 (sp u+40) = cmd.left ∧ Kept u z a ∧
      Link.AtPC text domain s k (ZstdPC.block+1182) b a := by
  have slots := mem.historySlots region
  obtain ⟨k,b,a,res,go⟩ := extra.resolve keep bits slots positive allowed enough hit
  have idx := mem.state.commandIndices (x := x) (y := y) region bounds ll off ml lit ofs mat
  have low : commandLeft q l o d x y < 2^64 := by
    have := bounds.remaining
    unfold commandLeft afterFields
    split <;> omega
  obtain ⟨indices,left⟩ := idx.afterHistory slots.apart low res.outside
  have state := mem.state.afterHistory region indices res.outside
  have kept : Kept u z a := by
    intro i spill index frame
    rw [res.outside i frame,store_outside _ _ _ _ _ spill]
    exact commandRAM.outside _ _ _ _ _ _ _ _ i index
  have := region.input.top
  have := region.frame
  refine ⟨k,b,a,⟨⟨res.toFixed,
    (res.same 18 (by decide)).trans extra.frame,(res.same 8 (by decide)).trans extra.out,
    (res.same 9 (by decide)).trans extra.base,(res.same 20 (by decide)).trans extra.page,
    (res.same 25 (by decide)).trans extra.width,(res.same 27 (by decide)).trans extra.space,
    ?_,?_,(res.same 26 (by decide)).trans extra.count⟩,
    (res.same 24 (by decide)).trans extra.available,?_⟩,⟨?_,?_,?_,?_⟩,?_,kept,go⟩
  · change b 22 = (view cmd).literals
    rw [description]; exact (res.same 22 (by decide)).trans extra.literal
  · change b 21 = (view cmd).length
    rw [description]; exact (res.same 21 (by decide)).trans extra.matchLen
  · change b 23 = (view cmd).distance
    rw [description]; exact res.distance
  · rw [description]; exact state
  · change RecentAt domain a (u 10) (view cmd).history.1 (view cmd).history.2.1 (view cmd).history.2.2
    rw [description]; exact res.history
  · exact (read_same _ _ fun i lo hi => kept i (by omega) (by omega) (by omega)).trans mem.remaining
  · have := region.below
    have := region.room
    refine ⟨mem.rom.mapped,?_⟩
    intro i hi
    rw [kept _ (by omega) (by omega) (by omega)]
    exact mem.rom.bytes i hi
  change readLE a 8 (sp u+40) = (view cmd).left
  rw [description]; exact left

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Iter

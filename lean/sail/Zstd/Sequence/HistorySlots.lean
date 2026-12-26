import Zstd.Sequence.LoopMemory
import Zstd.Sequence.Lookup
import Zstd.Sequence.TransitionFieldsRun
import Zstd.Sequence.ResolveHistory

/-! The first sequence sees the history installed by the decoder's
    two doubleword stores. Neither the three optional index updates
    nor the remaining-bit spill touches the pointer or those distances. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {u v w t r : Registers} {a m z : RAM} {q : SequenceStart}

private theorem away (m : RAM) (n p x b : Nat) (sep : b+8 ≤ p ∨ p+n ≤ b) :
    readLE (storeLE m n p x) 8 b = readLE m 8 b :=
  read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))

private theorem halves (m : RAM) (p : Nat) :
    readLE m 8 p = readLE m 4 p + readLE m 4 (p+4)*2^32 := by
  simp only [readLE,Nat.add_assoc,Nat.reduceAdd]
  omega

private theorem initialHistory (v : Registers) (a : RAM) :
    readLE (frameRAM v a) 4 (inner v+120) = 1 ∧
    readLE (frameRAM v a) 4 (inner v+124) = 4 ∧
    readLE (frameRAM v a) 4 (inner v+128) = 8 := by
  have pair : readLE (frameRAM v a) 8 (inner v+120) = 2^34+1 := by
    unfold frameRAM recent
    iterate 5 rw [away _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  have last : readLE (frameRAM v a) 8 (inner v+128) = 8 := by
    unfold frameRAM recent
    iterate 4 rw [away _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  rw [halves,show inner v+120+4 = inner v+124 from rfl] at pair
  rw [halves] at last
  have := read_fits (frameRAM v a) 4 (inner v+120)
  omega

structure HistorySlots (domain : Nat → Prop) (u : Registers) (a : RAM)
    (hist : Nat × Nat × Nat) : Prop where
  slot : RecentSlot domain a (sp u) (u 10)
  history : RecentAt domain a (u 10) hist.1 hist.2.1 hist.2.2
  apart : sp u+88 ≤ u 10
  mapped : Mapped domain 8 (sp u+40)

theorem TablesReady.historySlots (ready : TablesReady u (frameRAM v a) (v 10) r z q.tables q.input)
    (ctx : DirectFirst domain v m w u t a)
    (region : Region domain u (frameRAM v a) (v 10)) (ok : startExit u z = 825)
    (bounds : q.Bounds) : HistorySlots domain u (loopRAM u r z q) (1,4,8) := by
  obtain ⟨first,second,third⟩ := ready.loopRecent (q := q) region
  obtain ⟨one,two,three⟩ := initialHistory v a
  have := region.input.top
  have := region.frame
  have := region.above
  have := region.dest
  refine ⟨⟨by omega,fun i lo hi => region.input.mapped i (by omega) (by omega),
      (ready.initialSlots region ok bounds).recent⟩,
    ⟨by omega,fun i lo hi => region.header i (by omega) (by omega),
      first.trans ?_,second.trans ?_,third.trans ?_,by decide,by decide,by decide⟩,
    by omega,fun i lo hi => region.input.mapped i (by omega) (by omega)⟩
  · rw [ctx.call.state]; exact one
  · rw [ctx.call.state]; exact two
  rw [ctx.call.state]; exact three

variable {hist : Nat × Nat × Nat}

theorem HistorySlots.transition (h : HistorySlots domain u a hist) (ll off ml : Nat) :
    HistorySlots domain u (transitionRAM a (sp u) ll off ml) hist := by
  have keep (n p : Nat) (sep : p+n ≤ sp u+64 ∨ sp u+88 ≤ p) :
      readLE (transitionRAM a (sp u) ll off ml) n p = readLE a n p := by
    apply read_same
    intro i lo hi
    unfold transitionRAM
    iterate 3 rw [store_outside _ _ _ _ _ (by omega)]
  have := h.apart
  have d := h.history
  exact ⟨⟨h.slot.fits,h.slot.slot,(keep _ _ (by omega)).trans h.slot.ptr⟩,
    ⟨d.fits,d.region,(keep _ _ (by omega)).trans d.one,(keep _ _ (by omega)).trans d.two,
      (keep _ _ (by omega)).trans d.three,d.low,d.mid,d.high⟩,h.apart,h.mapped⟩

theorem HistorySlots.spill (h : HistorySlots domain u a hist) (left : Nat) :
    HistorySlots domain u (storeLE a 8 (sp u+40) left) hist := by
  have := h.apart
  exact ⟨h.slot.spill left,h.history.spill left (.inl (by omega)),h.apart,h.mapped⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

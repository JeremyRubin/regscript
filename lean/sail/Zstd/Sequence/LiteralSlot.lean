import Zstd.Sequence.Initial
import Zstd.Sequence.Stores

/-! The direct raw and repeated paths save a literal descriptor at
    stack bytes 96 through 111. Table parsing and the initial-state
    stores all leave this descriptor untouched. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxHeartbeats 200000

variable {domain : Nat → Prop} {u t : Registers} {work : Nat} {m z : RAM} {q : SequenceStart}

private theorem TablesReady.literalByte (ready : TablesReady u m work t z q.tables q.input)
    (region : Region domain u m work) (p : Nat) (lo : sp u+96 ≤ p) (hi : p < sp u+112) :
    loopRAM u t z q p = prepared u m p := by
  have := region.input.top
  have := region.frame
  have := region.above
  rw [loopRAM, statesRAM.outside _ _ _ _ _ _ _ (by omega) (by omega),
    startRAM.outside _ _ _ _ (by omega) (by omega) (by omega),
    ready.stable p (by omega) (by omega) (by omega) (by omega)]
  change tableRAM u m p = _
  rw [tableRAM,
    store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem TablesReady.literalFields (ready : TablesReady u m work t z q.tables q.input)
    (region : Region domain u m work) :
    readLE (loopRAM u t z q) 8 (sp u+96) = u 11+width u m ∧
    readLE (loopRAM u t z q) 4 (sp u+104) = kind (byte u m) ∧
    readLE (loopRAM u t z q) 4 (sp u+108) = literalCount u m := by
  have present : modeIndex u m < u 12 := ready.present
  unfold modeIndex used at present
  obtain ⟨ptr,tag,count⟩ := prepared.fields (m := m) region.input (by omega)
  refine ⟨(read_same _ _ ?_).trans ptr, (read_same _ _ ?_).trans tag, (read_same _ _ ?_).trans count⟩
  all_goals exact fun p lo hi => ready.literalByte (q := q) region p (by omega) (by omega)

theorem TablesReady.literalSlot (ready : TablesReady u m work t z q.tables q.input)
    (region : Region domain u m work) :
    readLE (loopRAM u t z q) 4 (sp u+108) = literalCount u m :=
  (ready.literalFields (q := q) region).2.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

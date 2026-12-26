import Zstd.Sequence.OutputSlots
import Zstd.Sequence.Indices
import Zstd.Sequence.LoopMemory

/-! Between the start of a sequence and the first output check the
    only writes are the indices, remaining-bit spill and history.
    The three logs end immediately before the history begins. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u t : Registers} {m a z z' : RAM}
  {q : SequenceStart} {l o d : Zstd.Entry} {work x y left ll off ml : Nat}

private theorem commandByte
    (outside : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i →
      z' i = storeLE (commandRAM u a q l o d x y) 8 (sp u+40) left i)
    (i : Nat) (spill : i < sp u+40 ∨ sp u+48 ≤ i) (indices : i < sp u+64 ∨ sp u+88 ≤ i)
    (history : i < u 10+24 ∨ u 10+36 ≤ i) : z' i = a i := by
  exact (outside i history).trans
    ((store_outside (commandRAM u a q l o d x y) 8 (sp u+40) left i spill).trans
      (commandRAM.outside u a q l o d x y i indices))

theorem StateSlots.afterHistory (st : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (region : Region domain u m work) (idx : Indices z' (sp u) ll off ml)
    (outside : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i →
      z' i = storeLE (commandRAM u a q l o d x y) 8 (sp u+40) left i) :
    StateSlots u work z' q.input q.tables ll off ml := by
  have := region.input.top
  have := region.frame
  have := region.above
  have := region.data
  have := st.cursor.bound
  have keep := commandByte outside
  have row {i : Nat} {table : Zstd.Table} (old : Installed u work a i table) (valid : i < 3) :
      Installed u work z' i table := by
    apply old.congr
    · intro p lo hi
      unfold tableLog at lo hi
      exact keep p (by omega) (by omega) (by omega)
    exact fun p lo hi => keep p (by omega) (by omega) (by omega)
  have word (p : Nat) (spill : p+8 ≤ sp u+40 ∨ sp u+48 ≤ p)
      (indices : p+8 ≤ sp u+64 ∨ sp u+88 ≤ p) (localWord : p+8 ≤ u 2) :
      readLE z' 8 p = readLE a 8 p :=
    read_same _ _ (fun i lo hi => keep i (by omega) (by omega) (by omega))
  refine ⟨⟨st.cursor.bound,?_,?_,?_⟩,row st.ll (by decide),row st.off (by decide),
    row st.ml (by decide),?_,?_,?_,?_,idx.matchLen,idx.length,idx.offset⟩
  · rw [word _ (by omega) (by omega) (by omega), st.cursor.ptr]
  · rw [word _ (by omega) (by omega) (by omega), st.cursor.len]
  · intro i hi
    rw [keep _ (by omega) (by omega) (by omega), st.cursor.bytes i hi]
  · rw [word _ (by omega) (by omega) (by omega), st.matchPtr]
  · rw [word _ (by omega) (by omega) (by omega), st.offsets]
  · rw [word _ (by omega) (by omega) (by omega), st.base]
  rw [word _ (by omega) (by omega) (by omega), st.recent]

theorem TablesReady.commandInput (ready : TablesReady u m work t z q.tables q.input)
    (region : Region domain u m work)
    (outside : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i →
      z' i = storeLE (commandRAM u (loopRAM u t z q) q l o d x y) 8 (sp u+40) left i)
    (i : Nat) (hi : i < u 12) : z' (u 11 + i) = m (u 11 + i) := by
  have := region.input.top
  have := region.frame
  have := region.data
  have := region.separate
  rw [commandByte outside _ (by omega) (by omega) (by omega),loopRAM,
    statesRAM.outside _ _ _ _ _ _ _ (by omega) (by omega),
    startRAM.outside _ _ _ _ (by omega) (by omega) (by omega),
    ready.stable _ (by omega) (by omega) (by omega) (by omega)]
  exact (tableRAM.scratch u m).outside region.input.space _ (by omega)

open Verifier in
theorem TablesReady.commandROM (ready : TablesReady u m work t z q.tables q.input)
    (region : Region domain u m work)
    (outside : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i →
      z' i = storeLE (commandRAM u (loopRAM u t z q) q l o d x y) 8 (sp u+40) left i) :
    Link.Rodata domain dataAddress rodata z' := by
  have rom := ready.loopROM (q := q) region
  refine ⟨rom.mapped,?_⟩
  intro i hi
  have := region.below
  have := region.room
  have := region.input.top
  have := region.frame
  rw [commandByte outside _ (by omega) (by omega) (by omega)]
  exact rom.bytes i hi

theorem TablesReady.commandLiteralFields (ready : TablesReady u m work t z q.tables q.input)
    (region : Region domain u m work)
    (outside : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i →
      z' i = storeLE (commandRAM u (loopRAM u t z q) q l o d x y) 8 (sp u+40) left i) :
    readLE z' 8 (sp u+96) = u 11+width u m ∧
    readLE z' 4 (sp u+104) = kind (byte u m) ∧
    readLE z' 4 (sp u+108) = literalCount u m := by
  have := region.input.top
  have := region.frame
  obtain ⟨ptr,tag,count⟩ := ready.literalFields (q := q) region
  refine ⟨(read_same _ _ ?_).trans ptr, (read_same _ _ ?_).trans tag, (read_same _ _ ?_).trans count⟩
  all_goals exact fun i lo hi => commandByte outside i (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

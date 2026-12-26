import Zstd.Sequence.Initial
import Zstd.Sequence.Stores

/-! The linked sequence setup leaves the read-only image below the stack
    and the three recent offsets between the logs and the flag intact. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxHeartbeats 200000

variable {domain : Nat → Prop} {u t : Registers} {work : Nat} {m z : RAM} {q : SequenceStart}

private theorem TablesReady.loopByte {setup : TableSetup u m}
    (ready : TablesReady u m work t z q.tables q.input setup)
    (region : Region domain u m work) (p : Nat)
    (outside : p < sp u-320 ∨ u 10+24 ≤ p ∧ p < u 10+36) : loopRAM u t z q p = m p := by
  have := region.input.top
  have := region.frame
  have := region.above
  rw [loopRAM, statesRAM.outside _ _ _ _ _ _ _ (by omega) (by omega),
    startRAM.outside _ _ _ _ (by omega) (by omega) (by omega),
    ready.stable p (by omega) (by omega) (by omega) (by omega)]
  exact setup.outside region.input.space p (by omega)

theorem TablesReady.loopROM {setup : TableSetup u m}
    (ready : TablesReady u m work t z q.tables q.input setup)
    (region : Region domain u m work) : Link.Rodata domain dataAddress rodata (loopRAM u t z q) := by
  refine ⟨region.rom.mapped,?_⟩
  intro i hi
  have := region.below
  rw [ready.loopByte (q := q) region _ (.inl (by omega))]
  exact region.rom.bytes i hi

theorem TablesReady.loopRecent {setup : TableSetup u m}
    (ready : TablesReady u m work t z q.tables q.input setup)
    (region : Region domain u m work) :
    readLE (loopRAM u t z q) 4 (u 10+24) = readLE m 4 (u 10+24) ∧
    readLE (loopRAM u t z q) 4 (u 10+28) = readLE m 4 (u 10+28) ∧
    readLE (loopRAM u t z q) 4 (u 10+32) = readLE m 4 (u 10+32) := by
  refine ⟨?_,?_,?_⟩
  all_goals exact read_same _ _ (fun p lo hi => ready.loopByte (q := q) region p (.inr (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

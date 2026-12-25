import WalkExecAllArgBankKeep

/-! The argument visitor stores two ULEBs in its frame, may advance
  one cursor, and publishes a local span. The reader and register
  view survive the cursor and span updates. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper : Nat}
variable {effects : ReleaseBatch.Effects State} {out : Option State} {arg : Arg}

theorem ArgBankState.words
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (keep : ∀ i, (i < w 11+16 ∨ w 11+24 ≤ i) →
      (i < Batch.base w+64 ∨ Batch.base w+72 ≤ i) → a i = m i)
    (input : Batch.Operands e.domain w (poolBase e.v) p len a rest) :
    ArgWrites e.v w e.workspace e.width a m ∧ SameRegisters e.v e.workspace e.width a m ∧
      ArgBankState e lengths storage w a p len id arity work calls rest st := by
  have := visit.stack
  have := visit.low
  have := visit.reader
  have := entry.top
  have := entry.machine
  have := entry.high
  have := entry.low
  have := state.cursors.length
  have := state.cursors.small
  have away := space.away
  unfold OutsideWrite at away
  have writes : ArgWrites e.v w e.workspace e.width a m := .words visit space.toWriteSpace keep
  have regs : SameRegisters e.v e.workspace e.width a m :=
    fun i area => keep i (by omega) (by unfold Batch.base; omega)
  refine ⟨writes,regs,⟨state.toArgMemory.taken visit entry space writes ?_ input,state.balance,state.view.keep regs⟩,
    state.toArgBanks.keep visit entry space arena writes rfl ?_⟩
  · exact fun i lo hi => keep i (by omega) (by unfold Batch.base; omega)
  exact state.cursors.keep (fun i lo hi => keep i (by omega) (by unfold Batch.base; omega))
    (fun i lo hi => keep i (by omega) (by unfold Batch.base; omega))

private theorem ArgBankState.localChanges
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (same : ∀ i, (i < w 2-240 ∨ w 2 ≤ i) →
      (i < e.workspace+16 ∨ e.workspace+1036 ≤ i) → a i = m i)
    (cursors : CursorRows e.v a e.workspace e.dir.cursorBanks next.ages)
    (banks : next.banks = st.banks) (registers : next.registers = st.registers)
    (balance : next.remaining = st.remaining) :
    ArgWrites e.v w e.workspace e.width a m ∧ SameRegisters e.v e.workspace e.width a m ∧
      ArgBankState e lengths storage w a p len id arity work calls bs next := by
  have := visit.stack
  have := visit.low
  have := visit.reader
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.separate
  have := space.machine
  have away := space.away
  have wire := space.outside
  unfold OutsideWrite at away wire
  have writes : ArgWrites e.v w e.workspace e.width a m :=
    fun i scratch _ _ _ _ lengths _ => same i scratch (by omega)
  have input : Batch.Operands e.domain w (poolBase e.v) p len a bs :=
    state.input.keep fun i area => same i (by omega) (by omega)
  have regs : SameRegisters e.v e.workspace e.width a m := fun i area => same i (by omega) (by omega)
  refine ⟨writes,regs,⟨state.toArgMemory.taken visit entry space writes ?_ input,
    balance.trans state.balance,?_⟩,state.toArgBanks.keep visit entry space arena writes banks cursors⟩
  · exact fun i lo hi => same i (by omega) (by omega)
  rw [registers]
  exact state.view.keep regs

theorem ArgBankState.scratch
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (same : ∀ i, i < Batch.base w-64 ∨ w 2 ≤ i → a i = m i) :
    ArgWrites e.v w e.workspace e.width a m ∧ SameRegisters e.v e.workspace e.width a m ∧
      ArgBankState e lengths storage w a p len id arity work calls bs st := by
  have := visit.stack
  have := visit.low
  have := state.cursors.length
  have := state.cursors.small
  have away := space.away
  unfold OutsideWrite at away
  unfold Batch.base at same
  exact state.localChanges visit entry space arena (fun i sp _ => same i (by omega))
    (state.cursors.keep (fun i lo hi => same i (by omega)) (fun i lo hi => same i (by omega))) rfl rfl rfl

theorem ArgBankState.cursor
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (inside : j < st.ages.length) (fits : n < 2^32)
    (same : ∀ i, i < Batch.base w-64 ∨ w 2 ≤ i →
      a i = storeLE m 4 (e.workspace+16+4*j) n i) :
    ArgWrites e.v w e.workspace e.width a m ∧ SameRegisters e.v e.workspace e.width a m ∧
      ArgBankState e lengths storage w a p len id arity work calls bs
        {st with ages := st.ages.set j n} := by
  have := visit.stack
  have := visit.low
  have := state.cursors.length
  have := state.cursors.small
  have away := space.away
  unfold OutsideWrite at away
  unfold Batch.base at same
  have updated := state.cursors.set arena j inside n fits
  refine state.localChanges visit entry space arena
    (fun i sp off => (same i (by omega)).trans (store_outside _ _ _ _ i (by omega))) ?_ rfl rfl rfl
  exact updated.keep (fun i lo hi => same i (by omega))
    (fun i lo hi => same i (by rw [List.length_set] at hi; omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

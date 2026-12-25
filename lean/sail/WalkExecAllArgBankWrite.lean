import WalkExecAllArgBankKeep

/-! Debiting and writing an already resolved argument preserve its
    cursor position, including a movement made earlier in this argument. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a : RAM} {w t : Registers}
  {lengths storage slots p len src index : Nat} {id arity : UInt8}
  {work : Work} {calls : UInt32} {st after : State} {bs xs : Bytes}

private theorem ArgBanks.unchanged (banks : ArgBanks e lengths storage st m)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : ArgWrites e.v w e.workspace e.width a m)
    (same : after.banks = st.banks) (ages : after.ages = st.ages)
    (cursor : ∀ i, e.workspace+16 ≤ i → i < e.workspace+16+4*st.ages.length → a i = m i) :
    ArgBanks e lengths storage after a := by
  refine banks.keep visit entry space arena writes same ?_
  rw [ages]
  have := visit.stack
  exact banks.cursors.keep (fun i lo hi =>
    writes.localByte visit entry space.toRegisterSpace i (by omega) (by omega)
      (by omega) (by omega) (by omega)) cursor

theorem ArgBankState.charged
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (next : Work) :
    ArgBankState e lengths storage w (receipt w m next) p len id arity next calls bs
      {st with remaining := next.remaining.toNat} := by
  refine ⟨⟨state.toArgMemory.charged visit entry space next, rfl,
    state.view.parsed visit entry space (fun _ _ _ => rfl) next⟩,
    state.toArgBanks.unchanged visit entry space arena (.charge visit) rfl rfl ?_⟩
  have := state.cursors.small
  have := state.cursors.length
  have := space.machine
  exact fun i lo hi => receipt_outside _ _ _ _ (by rw [visit.machine]; omega)

theorem ArgBankState.written
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (sp : t 2+176 = w 2) (input : LiteralAt m src xs)
    (source : WriteSource e.domain e.v src xs.length) (small : index < 15)
    (bound : xs.length ≤ 520) (fits : ordinarySlot e.v m index → xs.length ≤ e.width) :
    ArgBankState e lengths storage w (registerRAM e.v t m e.workspace e.width index src xs.length)
      p len id arity work calls bs
      {st with registers := fun r => if r.val = index then xs else st.registers r} := by
  have updated := state.view.updated (visit.cellArea space.toRegisterSpace sp)
    (input.saved source visit space.toWriteSpace sp) small bound fits
  refine ⟨⟨state.toArgMemory.written visit entry space sp small bound fits, state.balance, updated⟩,
    state.toArgBanks.unchanged visit entry space arena
      (.write visit space.toWriteSpace sp small bound fits) rfl rfl ?_⟩
  have := state.cursors.small
  have := state.cursors.length
  have := visit.low
  have := visit.stack
  have := space.room
  have away := space.away
  unfold OutsideWrite at away
  intro i lo hi
  exact registerRAM.keep small bound fits (by omega) (by unfold CellWrite.base; omega)
    (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

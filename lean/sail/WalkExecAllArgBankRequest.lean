import WalkExecAllArgBankState
import BatchCursorRequest

/-! Supply the executed batch cursor from the live table and workspace. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper cursor : Nat}

theorem ArgBankState.request
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (found : st.banks[b.toNat]? = some bank)
    (nz : selector ≠ 0) (binding : e.dir.cursorBanks[(selector-1)/2]? = some b) :
    ∃ prev, st.ages[(selector-1)/2]? = some prev ∧ (selector-1)/2 < st.ages.length ∧
      bank.values.length < 2^32 ∧
      Batch.Cursor.Request e.domain w m (poolBase e.v) selector (e.workspace+16)
        e.dir.cursorBanks.length b.toNat prev bank.values.length := by
  have data := state.cursors
  obtain ⟨inside, selected⟩ := List.getElem?_eq_some_iff.mp binding
  have index := (List.getElem?_eq_some_iff.mp found).choose
  have := state.rows.limit
  have := data.length
  have := data.small
  have := arena.headerSize
  have := arena.fits
  have := entry.top
  have := entry.low
  have := entry.high
  have := entry.room
  have := entry.machine
  have := visit.stack
  have := visit.low
  have := visit.machine
  have := visit.reader
  have := space.room
  have away := space.away
  unfold OutsideWrite at away
  obtain ⟨_, _, info, _⟩ := state.rows.row b.toNat bank found
  have valid : (selector-1)/2 < st.ages.length := by omega
  have offset : poolBase e.v = e.v 2+8184 := rfl
  have low : Batch.base w+176 = w 2 := by unfold Batch.base; omega
  have fields : Batch.Bindings e.domain w (poolBase e.v) e.dir.cursorBanks.length m := by
    refine ⟨⟨by omega, fun i lo hi => entry.mapped i (by omega) (by omega), by omega, by omega⟩,
      ?_, ⟨by omega, fun i lo hi => entry.stack i (by omega) (by omega), by omega, by omega⟩,
      data.count, data.small, ?_⟩
    · rw [visit.machine]; exact state.budget.pool
    exact fun i live =>
      ⟨by omega, fun r lo hi => entry.stack r (by omega) (by omega), by omega, by omega⟩
  refine ⟨_, List.getElem?_eq_getElem valid, valid, Nat.lt_of_le_of_lt info.row.countBound (by decide),
    visit.fits, by omega, ?_, ⟨by omega, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩, fields, ⟨nz, by omega⟩,
    ?_, by omega, data.pointer, data.age _ valid, info.row.countEq⟩
  · intro i lo hi
    by_cases old : e.v 2-256 ≤ i
    · exact entry.stack i old (by omega)
    exact space.extra i (by omega) (by omega)
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  · unfold BankOp.Cursor.position; omega
  · unfold BankOp.Cursor.position; exact fun i lo hi => arena.mapped i (by omega) (by omega)
  · unfold BankOp.Cursor.position; omega
  rw [show poolBase e.v+(selector-1)/2+1592 = e.v 2+9776+(selector-1)/2 by omega,
    data.binding _ inside, selected]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

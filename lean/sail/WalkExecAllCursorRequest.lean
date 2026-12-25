import WalkExecAllAgeRead
import ExecBankCursorCall

/-! Bind a validated cursor selector to its current workspace age and bank. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v w u : Registers}
  {m a z : RAM} {lengths storage slots pos cursor pc start id op fuel : Nat}
  {b tag : UInt8} {work : Work} {calls : UInt32} {bs tail rest : Bytes}
  {age : Option BankAge} {bank : ReleaseMachine.Bank}
  {policy take reader writer cell : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.cursorRequest {selector : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (found : st.banks[id]? = some bank)
    (nz : selector ≠ 0) (binding : e.dir.cursorBanks[(selector-1)/2]? = some id.toUInt8) :
    ∃ prev, st.ages[(selector-1)/2]? = some prev ∧ (selector-1)/2 < st.ages.length ∧
      bank.values.length < 2^32 ∧
      BankOp.Cursor.Request e.domain v m (poolBase e.v) selector (e.workspace+16)
        e.dir.cursorBanks.length id prev bank.values.length := by
  have entry := handler.ctrl.entry
  have data := ready.cells.cursors
  have rows := ready.cells.rows
  obtain ⟨inside, selected⟩ := List.getElem?_eq_some_iff.mp binding
  have index := (List.getElem?_eq_some_iff.mp found).choose
  have := rows.limit
  have := data.length
  have := data.small
  have := handler.arena.headerSize
  have := handler.arena.fits
  have := handler.arena.safe.1
  have := entry.top
  have := entry.low
  have := entry.high
  have := entry.room
  have := entry.machine
  have := caller.sp
  have := caller.machine
  obtain ⟨_, _, info, _⟩ := rows.row id bank found
  have valid : (selector-1)/2 < st.ages.length := by omega
  refine ⟨_, List.getElem?_eq_getElem valid, valid, Nat.lt_of_le_of_lt info.row.countBound (by decide),
    ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨nz, by omega⟩, data.small, data.count,
    ?_, by omega, data.pointer, data.age _ valid, info.row.countEq⟩
  · unfold poolBase; omega
  · unfold BankOp.base; omega
  · unfold BankOp.base; exact fun i lo hi => entry.stack i (by omega) (by omega)
  · unfold BankOp.base poolBase; omega
  · unfold BankOp.base; exact fun i lo hi => entry.stack i (by omega) (by omega)
  · unfold BankOp.base; exact fun i lo hi => entry.stack i (by omega) (by omega)
  · unfold poolBase; omega
  · unfold poolBase; exact fun i lo hi => entry.stack i (by omega) (by omega)
  · unfold BankOp.Cursor.position; omega
  · unfold BankOp.Cursor.position; exact fun i lo hi => handler.arena.mapped i (by omega) (by omega)
  · unfold BankOp.Cursor.position BankOp.base poolBase; omega
  · omega
  · exact fun i lo hi => entry.mapped i (by omega) (by omega)
  · rw [caller.machine]; exact ready.state.budget.pool
  rw [show poolBase e.v+(selector-1)/2+1592 = e.v 2+9776+(selector-1)/2 by unfold poolBase; omega,
    data.binding _ inside, selected, UInt8.toNat_ofNat_of_lt' (show id < 256 by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

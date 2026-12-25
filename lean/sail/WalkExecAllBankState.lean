import WalkExecAllBankSlots

/-! Commit the selected bank row and its physical slot mapping in
  one state transition. The reader, caller, cursors, machine receipt
  and all other banks survive this operation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}

theorem Cells.bankEdit
    (data : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (found : st.banks[id]? = some bank)
    (decl : (residentBanks e.dir.banks)[id]? = some b)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank b first)
    (plan : next < b.capacity ∧ values.length ≤ b.capacity ∧
      BankIndices bank.values values first next b.capacity change)
    (head : readLE a 4 (poolBase e.v+24 * id+8) = next)
    (count : readLE a 4 (poolBase e.v+24 * id+12) = values.length)
    (memory : BankMemory e id lengths storage b change a m) :
    Cells e lengths storage {st with banks := st.banks.set id {bank with values}} a := by
  have rows := data.rows.updated found decl row memory.rows head count plan.1 plan.2.1
  have same := memory.control
  exact {
    regs := same.registers data.regs
    clear := (read_same _ _ (fun k lo hi => same.stack k (by omega) (by omega) (by omega))).trans data.clear
    banks := memory.moveBanks handler data found decl row plan.2.2 head rows
    clean := data.clean
    fits := memory.fits data found row plan.2.2
    rows := rows
    backing := data.backing
    cursors := data.cursors.keep (fun j lo hi => same.stack j (by omega) (by omega) (by omega))
      (fun j lo hi => same.regs j (.inl (by
        have := data.cursors.small
        have := data.cursors.length
        omega)))
  }

variable {k : Scope} {pos cursor : Nat} {rest : Bytes} {work : Work} {calls : UInt32}

theorem WriteState.bankEdit
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (found : st.banks[id]? = some bank)
    (decl : (residentBanks e.dir.banks)[id]? = some b)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank b first)
    (plan : next < b.capacity ∧ values.length ≤ b.capacity ∧
      BankIndices bank.values values first next b.capacity change)
    (head : readLE a 4 (poolBase e.v+24 * id+8) = next)
    (count : readLE a 4 (poolBase e.v+24 * id+12) = values.length)
    (memory : BankMemory e id lengths storage b change a m) :
    WriteState e lengths storage k pos rest {st with banks := st.banks.set id {bank with values}}
      a work calls cursor := by
  have cells := ready.cells.bankEdit handler found decl row plan head count memory
  have same := memory.control
  obtain ⟨frames, idle⟩ := same.live ready.frames ready.idle
  have counters := ready.words.keep (fun i lo hi => same.machine i (by omega) (by omega))
  have metadata := ready.metadata.keep (fun i field => same.machine i (by omega) (by omega))
    (fun i relevant => same.stack i (by omega) (by omega) (by omega))
    (ready.metadata.active.keep (fun i lo hi => same.machine i (by omega) (by omega)) same.caller)
    (ready.metadata.cache.machine same.machine)
  exact ⟨same.executed ready.state, frames, ready.root, ready.head, idle,
    ready.stream.keep (fun i lo hi => same.machine i (by omega) (by omega)),
    ready.remaining, ready.bound,
    ⟨counters.spent, counters.remaining, counters.dispatched, counters.hashCalls, counters.hashBlocks⟩,
    fun i live away => (same.caller i live away).trans (ready.kept i live away),
    metadata, ready.backed, cells⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

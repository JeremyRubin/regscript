import WalkExecAllArgBatch
import WalkExecTarget
import WalkExecVisitCharge

/-! Charge each later BATCH record before its first argument and select the compiled target. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge Native.Execute

structure BatchPaid (e : Main) (lengths storage cursor : Nat) (callerRAM : RAM)
    (l : Site) (defs : List Routine) (cur : Suspended) (fs : List Suspended)
    (frames : List Saved) (ids : List Nat) (id arity : UInt8) (st : State)
    (s : Cpu) (m : RAM) (work : Work) (calls : UInt32) : Prop where
  state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
    e.addr e.bytes work calls cur fs
  ready : CallReady e lengths storage cursor callerRAM cur frames ids st m
  selection : Selection e.v m id arity
  target : ∃ first wire defn,
    (e.dir.starts.2.zip e.dir.routines)[id.toNat]? = some (first,wire) ∧
    defs[id.toNat]? = some defn ∧ routineUsing Extensions.reader e.dir (first,wire) = some defn ∧
    Callee e.v m (e.caller 11) e.program e.dir.routines.length id.toNat first wire.length defn.peak
  args : ∃ w fuel, BatchCaller e.domain e.v w e.caller e.pc m e.site e.owner ∧
    Batch.Arguments e.text e.domain s l w (e.site+264) (poolBase e.v) fuel m
      (row e.v id.toNat) arity

variable {e : Main} {lengths storage cursor slots fee p len : Nat} {l : Site}
  {callerRAM m : RAM} {cur : Suspended} {fs : List Suspended} {frames : List Saved}
  {ids : List Nat} {id arity : UInt8} {st : State} {s : Cpu} {work : Work} {calls : UInt32}
  {defs : List Routine}

theorem CallReady.batchCharge
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur fs)
    (visit : VisitOutcome e.text e.domain s e.v e.caller e.pc m e.site e.owner l
      e.dir.routines.length (.routine id))
    (driver : DriverCode e.text e.site e.start l)
    (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (compiled : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (inputs : (arities e.dir)[id.toNat]? = some arity) :
    if st.remaining = 0 then e.result none s
    else BatchPaid e lengths storage cursor callerRAM l defs cur fs frames ids id arity
      (dispatchState st) s (Batch.update e.v m (Batch.unitCost work) (calls+1))
      (Batch.unitCost work) (calls+1) := by
  obtain ⟨_, first, wire, defn, eq, body, found, source⟩ :=
    preflightDecision.target decision parsed inputs
  rw [compiled] at eq
  cases eq
  obtain ⟨_, data, recorded, table⟩ := ready.metadata.table defs compiled
  obtain ⟨selection, target⟩ := data.routine parsed recorded table inputs body found
  have debit := visit.charge driver execute entry selection state.budget
  have balance := ready.words.remaining.symm.trans state.budget.balance
  rw [balance]
  unfold VisitDebit at debit
  split
  · rename_i empty
    rw [if_pos empty] at debit
    exact ⟨m, debit.2, ready.kept, by simp⟩
  rename_i funded
  rw [if_neg funded] at debit
  obtain ⟨_, w, fuel, caller, args⟩ := debit
  have same : Batch.update w m (Batch.unitCost work) (calls+1) =
      Batch.update e.v m (Batch.unitCost work) (calls+1) := by
    rw [Batch.update, caller.call.machine]
    rfl
  rw [same] at caller args
  have updated := ready.batchDebit entry space arena state.budget funded
  obtain ⟨_, data', recorded', table'⟩ := updated.metadata.table defs compiled
  obtain ⟨selection', target'⟩ := data'.routine parsed recorded' table' inputs body found
  exact ⟨(state.charged entry (w := e.v) rfl).2, updated, selection',
    ⟨first,wire,defn,body,found,source,target'⟩, w, fuel, caller, args⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

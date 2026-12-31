import WalkExecAllBatchCharge
import WalkExecAllCallReader
import WalkExecAllRecordRun

/-! Resume successive BATCH records at a fixed caller depth and charge each record separately. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge Native.Execute

/-- All records share the caller's saved range. Each successful record
    returns a new register file, cursor positions, and control receipt. -/
def BatchPending (e : Main) (lengths storage : Nat) (callerRAM : RAM) (fs : List Suspended)
    (frames : List Saved) (ids : List Nat) (base limit : Nat) (bs : Bytes) (st : State) (s : Cpu) :=
  ∃ f : Suspended, f.batch = true ∧ f.first = base ∧ f.len = limit ∧ f.rest e.program = bs ∧
    ∃ m work calls cursor, CalleeReturn e s m work calls f fs ∧
      CallReady e lengths storage cursor callerRAM f frames ids st m

variable {e : Main} {lengths storage slots fee base limit p len : Nat}
  {callerRAM : RAM} {fs : List Suspended} {frames : List Saved}
  {ids : List Nat} {ifs : Nat} {id arity : UInt8} {bs rest next : Bytes} {args : List Arg}
  {st : State} {s : Cpu} {l : Site} {svc : Link.Services}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {call : ReleaseControl.Invoke State} {inv : DataInvariant} {more : List Call}

private theorem validRecord (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (valid : id ≠ 255) (inputs : (arities e.dir)[id.toNat]? = some arity) :
    Batch.onWire true e.dir.routines.length (id::bs) = .routine id := by
  have bound := (List.getElem?_eq_some_iff.mp inputs).choose
  rw [arities, List.length_map, (NanoBase.DirectorySpans.facts parsed).arities] at bound
  simp [Batch.onWire, decideId, valid, bound]

/-- The next record sees exactly the remaining bytes. Its argument
    parser runs only after the driver's additional debit succeeds. -/
theorem BatchPending.paidRecord
    (pending : BatchPending e lengths storage callerRAM fs frames ids base limit (id::bs) st s)
    (driver : DriverCode e.text e.site e.start l)
    (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (compiled : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (valid : id ≠ 255) (inputs : (arities e.dir)[id.toNat]? = some arity)
    (read : readArgs e.dir.cursorBanks.length arity.toNat bs = some (args,next))
    (step : ∀ {cursor} {cur : Suspended} {m work calls}, cur.first = base → cur.len = limit →
      readArgs e.dir.cursorBanks.length arity.toNat (cur.rest e.program) = some (args,next) →
      BatchPaid e lengths storage cursor callerRAM l defs cur fs frames ids id arity
        (dispatchState st) s m work calls →
      ServiceRun svc (e.model inv effects defs) s
        ((loadArgs (callEffects effects call ids ifs) e.dir.cursorBanks args 0
          (dispatchState st)).bind (call ids ifs id.toNat))
        (BatchPending e lengths storage callerRAM fs frames ids base limit next)) :
    ServiceRun svc (e.model inv effects defs) s
      (invokeRecord (callEffects effects call ids ifs) e.dir.cursorBanks 0x5d id args st)
      (BatchPending e lengths storage callerRAM fs frames ids base limit next) := by
  obtain ⟨f,batch,first,size,head,_,_,_,_,back,ready⟩ := pending
  obtain ⟨_,_,state,updated,out⟩ := back.batchReady ready driver entry space arena batch
  rw [head, validRecord parsed valid inputs] at out
  have charged := updated.batchCharge state out driver execute entry space arena decision
    parsed compiled inputs
  simp only [invokeRecord, recordArgs, recordState, true_and, ↓reduceIte]
  split at charged
  · rename_i empty
    rw [if_pos empty, Option.bind_none]
    exact .reject charged
  rename_i paid
  rw [if_neg paid]
  exact step (cur := f.afterId e.program) first size (by rw [Suspended.rest_after head]; exact read) charged

theorem Records.replay
    (records : Records e.dir bs more rest)
    (driver : DriverCode e.text e.site e.start l)
    (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (compiled : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (meter : UnitDispatch effects)
    (step : ∀ {id arity : UInt8} {args next cursor} {cur : Suspended} {u t m work calls}, id ≠ 255 →
      (arities e.dir)[id.toNat]? = some arity → cur.first = base → cur.len = limit →
      readArgs e.dir.cursorBanks.length arity.toNat (cur.rest e.program) = some (args,next) →
      BatchPaid e lengths storage cursor callerRAM l defs cur fs frames ids id arity u t m work calls →
      ServiceRun svc (e.model inv effects defs) t
        ((loadArgs (callEffects effects call ids ifs) e.dir.cursorBanks args 0 u).bind
          (call ids ifs id.toNat))
        (BatchPending e lengths storage callerRAM fs frames ids base limit next))
    (pending : BatchPending e lengths storage callerRAM fs frames ids base limit bs st s) :
    ServiceRun svc (e.model inv effects defs) s
      (visit (callEffects effects call ids ifs) e.dir.cursorBanks more st)
      (BatchPending e lengths storage callerRAM fs frames ids base limit (255::rest)) := by
  apply records.run (ready := BatchPending e lengths storage callerRAM fs frames ids base limit)
    meter _ (fun h => .done h) pending
  intro id arity tail args next u t valid inputs read here
  exact here.paidRecord driver execute entry space arena decision parsed compiled valid inputs read
    (fun start endPos parse paid => step valid inputs start endPos parse paid)

/-- The terminator belongs to the batch, so only the caller's suffix
    is visible to the following instruction. -/
theorem BatchPending.resume {k : Scope} {pos : Nat}
    (pending : BatchPending e lengths storage callerRAM e.activation.stack (k.saved e.activation) k.ids
      (e.activation.origin e.dir) (pos+bs.length) (255::bs) st s)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (caller : Protected e callerRAM) (root : k.aligned e.activation) (backed : k.backed e) :
    e.live (invariant e (Cells e lengths storage)) k pos bs st s := by
  obtain ⟨f,batch,first,size,head,_,_,_,_,back,ready⟩ := pending
  exact back.resume ready code entry space arena caller root backed
    first size (by rw [batch]; exact head)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

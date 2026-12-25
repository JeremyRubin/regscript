import WalkExecArgRecord

/-! Start at a funded call header. Resolve the actual routine ID and
  descriptor, then run the local literal list through callee entry
  or the appropriate cleanup path for all three call forms. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}
variable {first : Nat} {peak : RoutineDepth.Frames} {answer : Option ReleaseMachine.State}
variable {cost : Nat} {defs : List ReleaseControl.Routine}
  {defn : ReleaseControl.Routine} {wire : List UInt8}

def LiteralCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : Bytes)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) (live peak : RoutineDepth.Frames)
    (b id : UInt8) (bs : Bytes) (first len workspace width : Nat) (rest : Bytes)
    (answer : Option ReleaseMachine.State) :=
  debit 1 work = some (true, Batch.unitCost work) ∧
    ∃ w a, let initial := Batch.update w (consumed w cur.len b (id::bs) m)
                              (Batch.unitCost work) (calls+1)
      ExecCall v w site owner ∧ VisitWrites v a initial ∧ TableIntact v a m ∧ KeepsStream v a m ∧
      if b = 0x5e ∧ fs ≠ [] then ThroughFree text domain s v caller pc a site owner false
      else RecordResult text domain s v caller pc a site owner (Batch.unitCost work) (calls+1) b id
        (fun mem paid number => Link.ThroughMoves text domain
          (LoadedCall text domain v caller pc mem site start owner l program count addr bytes
            paid number ((cur.afterId program).afterId program) fs live peak b first len
            workspace width rest answer) s)

theorem AtWalk.loadLiterals
    (walk : AtWalk text domain s v caller pc m site start owner program dir.routines.length
      addr bytes work calls cur fs)
    (headers : Headers text bytes addr start) (code : Layout text start l)
    (driver : DriverCode text site start l) (guard : Batch.Guard (loadLinked text 0) l)
    (execute : Batch.Execute (loadLinked text 0) l) (invoke : Batch.Invoke text l)
    (writer : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take)
    (entry : DequeCaller domain v caller pc) (head : cur.rest program = b::id::bs)
    (kind : IsCall b) (shared : SharedDepth v m cur live) (funded : work.remaining.toNat ≠ 0)
    (data : RuntimeDirectory domain v z program (caller 11) addr bytes dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (recorded : Recorded v 0 z defs)
    (table : TableIntact v m z)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (space : ArgSpace domain v workspace width (caller 11) program.length)
    (constants : ArgSpace domain v workspace width addr bytes.length)
    (regs : CallRegisters v m workspace width st.registers)
    (balance : st.remaining = work.remaining.toNat)
    (clear : b = 0x5e → fs = [] → readLE m 2 (v 2+10058) = 0)
    (read : readArgs banks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    LiteralCall text domain s v caller pc m site start owner l program dir.routines.length addr bytes
      work calls cur fs live defn.peak b id bs first wire.length workspace width rest
      (loadArgs effects banks (values.map Arg.literal) 0 (recordState (dispatchState st) b)) := by
  obtain ⟨paid, w, step, intact, keep⟩ :=
    walk.instruction headers entry head kind.pending funded
  obtain ⟨a, writes, result⟩ := step.readCall code driver guard invoke entry (keep live shared) kind
  have tableNow := writes.driver.table.trans intact
  have header := (step.call.consume step.args entry walk.2.driver head).1
  have initial := writes.before.trans ((BeforeArgs.charge step.call.machine).trans header.before)
  refine ⟨paid, w, a, step.call, writes, tableNow, ?_, ?_⟩
  · have := entry.top
    have := entry.high
    have := entry.machine
    exact fun {_ _} h => h.keep fun k lo hi => initial k (by omega) (by omega) (by omega)
  split
  · rename_i nested
    rw [if_pos nested] at result
    exact result
  rename_i allowed
  rw [if_neg allowed] at result
  obtain ⟨state, depths, out⟩ := result
  have same := tableNow.trans table
  obtain ⟨fields, target⟩ := data.routine parsed recorded same inputs body summary
  have suffix := Suspended.rest_after head
  have choice : Batch.onWire false dir.routines.length ((cur.afterId program).rest program) =
      .routine id := by
    rw [suffix]
    simp [Batch.onWire, decideId, target.number]
  rw [choice] at out
  have visible : CallRegisters v a workspace width (dispatchState st).registers :=
    regs.keep initial entry space
  have fresh (restore : b = 0x5e) : readLE a 2 (v 2+10058) = 0 :=
    (initial.dirtyWord entry).trans (clear restore
      (Classical.byContradiction fun suspended => allowed ⟨restore, suspended⟩))
  have record := DirectOutcome.record out code driver execute entry state depths fields
  apply record.withRegisters entry space visible
    (fun restore r => by simp [dirtyBit, fresh restore]) (dispatchState.balance balance funded)
  intro mem remaining number untouched localRegs credit args
  obtain ⟨selection, calleeData⟩ := data.routine parsed recorded (untouched.trans same)
    inputs body summary
  rw [← Suspended.rest_after suffix] at read
  exact args.loadLiterals entry space constants localRegs.fields selection credit localRegs.view
    writer ops read model limit capacity calleeData code driver invoke

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

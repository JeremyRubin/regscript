import WalkExecAllBatchLoad
import WalkExecAllBatchCharge
import WalkExecAllActivate

/-! The continuation visitor invokes the selected routine without
    another rs_walk_step frame. Its caller is the driver at site+264. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {m callerRAM : RAM} {w t : Registers} {s : Cpu}
  {lengths storage slots cursor first fee : Nat}
  {id arity : UInt8} {work : Work} {calls : UInt32} {st : State}
  {rest wire : Bytes} {l : Site} {reader take writePC cell cursorPC helper : Nat}
  {effects : ReleaseBatch.Effects State} {args : List Arg}
  {cur : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat}
  {defs : List Routine} {defn : Routine}

def BatchEntered (e : Main) (lengths storage cursor : Nat) (callerRAM : RAM)
    (cur : Suspended) (fs : List Suspended) (frames : List Saved) (ids : List Nat)
    (work : Work) (calls : UInt32) (first len : Nat) (peak : RoutineDepth.Frames)
    (st : State) (s : Cpu) :=
  if Batch.admitted fs.length e.dir.routines.length ⟨ids.length, ifs frames⟩ peak then
    ∃ a, CallReady e lengths storage cursor callerRAM (calleeReader cur first len)
        frames ids st a ∧
      AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
        e.dir.routines.length e.addr e.bytes (calleeReader cur first len)
        ({cur with batch := true}::fs) frames ids a work calls
  else e.result none s

def BatchLoaded (e : Main) (lengths storage cursor : Nat) (callerRAM : RAM)
    (defs : List Routine) (cur : Suspended) (fs : List Suspended)
    (frames : List Saved) (ids : List Nat) (id : UInt8) (rest : Bytes) (calls : UInt32)
    (final : State) (back : Cpu) :=
  ∃ work first wire defn, (e.dir.starts.2.zip e.dir.routines)[id.toNat]? = some (first,wire) ∧
    defs[id.toNat]? = some defn ∧ routineUsing Extensions.reader e.dir (first,wire) = some defn ∧
    BatchEntered e lengths storage cursor callerRAM (cur.afterArgs rest) fs frames ids work calls
      first wire.length defn.peak final back

theorem enterVisit
    (call : BatchCaller e.domain e.v w e.caller e.pc m e.site e.owner)
    (start : Batch.InCall e.text e.domain s w t (e.site+264) (poolBase e.v)
      (row e.v id.toNat) m (l.start+97))
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur fs)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (driver : DriverCode e.text e.site e.start l)
    (invoke : Batch.Invoke e.text l)
    (positive : 0 < wire.length)
    (target : Callee e.v m (e.caller 11) e.program e.dir.routines.length id.toNat first
      wire.length defn.peak) :
    BatchEntered e lengths storage cursor callerRAM cur fs frames ids work calls
      first wire.length defn.peak st s := by
  have out := call.visitor.invoke entry invoke start state.driver ready.live.shared target
  unfold AfterCall at out
  unfold BatchEntered
  split
  · rename_i pass
    rw [if_pos pass] at out
    obtain ⟨result, pushed, _⟩ := out
    have small : fs.length < 255 := Nat.lt_of_lt_of_le pass.1 state.driver.data.directory.small
    obtain ⟨_, d, ok⟩ := call.returned result
      (fun _ lo _ => pushRAM.spills call.call.reader small lo)
    have loop := d.continued driver.batch driver.image ok
    have step := firstStep (e := e) (wire := wire) loop pushed driver entry positive
    have full := state.enter entry call.call.reader small pushed
    have changed := ready.push (first := first) (size := wire.length) (p' := e.caller 11+first)
      entry space arena call.call.reader small
    simp only [suspendedCaller, call.call.kind, decide_true] at full
    exact ⟨_, changed, ⟨step, full⟩, changed.live⟩
  rename_i failed
  rw [if_neg failed] at out
  obtain ⟨_, d, zero⟩ := call.returned out (fun _ _ _ => rfl)
  exact ⟨m, d.rejected driver.batch driver.image driver.status driver.exit
    (by rw [zero]; decide), ready.kept, by simp⟩

theorem BatchPaid.load {inv : DataInvariant} {opsModel : ReleaseControl.Effects State}
    (paid : BatchPaid e lengths storage cursor callerRAM l defs cur fs frames ids id arity
      st s m work calls)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (advance : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (read : readArgs e.dir.cursorBanks.length arity.toNat (cur.rest e.program) = some (args, rest))
    (model : BankArgEffects effects) (limit : arity.toNat ≤ 15) (width : e.width = 520)
    (driver : DriverCode e.text e.site e.start l) (invoke : Batch.Invoke e.text l)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee)) :
    Run (e.model inv opsModel defs) s (loadArgs effects e.dir.cursorBanks args 0 st)
      (BatchLoaded e lengths storage cursor callerRAM defs cur fs frames ids id rest calls) := by
  obtain ⟨w, _, call, start⟩ := paid.args
  have run := loadVisit call start paid.ready paid.state entry space constants arena
    paid.selection writer ops advance linked peek read model limit width driver
  have visit := batchWriter call
  apply run.map
  rintro back ⟨a, writes, loaded⟩
  have keep := ArgKept.written entry space visit writes
  cases out : loadArgs effects e.dir.cursorBanks args 0 st with
  | none =>
    rw [out] at loaded
    exact ⟨a, loaded, fun i live away => (keep.caller i live away).trans
      (paid.ready.kept i live away), by simp⟩
  | some final =>
    rw [out] at loaded
    obtain ⟨next, total, balance, regs, banks, saved, state, held, _, hit⟩ := loaded
    have ready := paid.ready.arguments (rest := rest) entry space model out paid.state.budget
      visit writes total balance state.budget regs banks saved
    obtain ⟨first, wire, defn, body, found, compiled, target⟩ := paid.target
    exact ⟨next, first, wire, defn, body, found, compiled,
      enterVisit (defn := defn) held hit ready state entry space arena driver invoke
        (routine_nonempty parsed body) (keep.table.target paid.state.driver.data.directory.small target)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

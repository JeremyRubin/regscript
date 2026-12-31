import WalkExecAllAdmission
import WalkExecAllCallReady
import WalkExecCalleeReplay
import WalkExecResumeBytes

/-! Start the linked routine with the admitted call stack and the exact post-argument registers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 280000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge Native.Execute

variable {svc : Link.Services} {e : Main} {l : Site}
  {lengths storage cursor slots fee p len first id : Nat}
  {callerRAM m : RAM} {cur : Suspended} {fs : List Suspended}
  {frames : List Saved} {ids : List Nat} {ifs : Nat}
  {st : State} {s : Cpu} {work : Work} {calls : UInt32}
  {b : UInt8} {wire : Bytes} {defn : Routine} {defs : List Routine}
  {inv : DataInvariant} {effects : ReleaseControl.Effects State}
  {live : Scope → Nat → Bytes → State → Cpu → Prop}

theorem CallReady.push {w : Registers} {n size p' : Nat}
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (reader : w 11 = e.v 2+10088) (small : n < 255) :
    CallReady e lengths storage cursor callerRAM (calleeReader cur first size) frames ids st
      (pushRAM e.v w m n cur p' size) := by
  have outside := returnAddress.bound (v := e.v) small
  apply ready.driver (next := calleeReader cur first size) entry space arena
    (CallWrites.push (cur := cur) (len := size) (p := p') reader small) rfl
  intro i lo hi
  exact pushRAM.keep (n := n) (cur := cur) (p := p') (size := size) reader (by omega) (by omega) (by omega)

theorem firstStep {f : Suspended} {a : RAM}
    (loop : AtLoop e.text e.domain s e.v e.caller e.pc a e.site e.owner)
    (state : DriverState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
      (calleeReader cur first wire.length) (f::fs))
    (driver : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (positive : 0 < wire.length) :
    FirstExec e.text e.domain s e.v e.caller e.pc a e.site e.start e.owner := by
  have step := loop.inspect driver.entry driver.check driver.image entry state.stack
  have waiting : ¬ returnReady e.v a f := fun h => Nat.ne_of_lt positive (state.ready.mp h).1
  rwa [if_neg waiting] at step

/-- The driver's return test is false at the first byte of any parsed
    routine. A zero-length declaration borrows a previous nonempty body. -/
theorem CallReady.start
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (run : Entered e.text e.domain s e.v e.caller e.pc m e.site e.start e.owner l
      e.program e.dir.routines.length e.addr e.bytes work calls cur fs
      ⟨ids.length,ifs⟩ defn.peak b first wire.length)
    (driver : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (positive : 0 < wire.length)
    (admitted : Batch.admitted fs.length e.dir.routines.length ⟨ids.length,ifs⟩ defn.peak) :
    ∃ a, CallReady e lengths storage cursor callerRAM (calleeReader cur first wire.length)
        frames ids st a ∧
      AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
        e.dir.routines.length e.addr e.bytes (calleeReader cur first wire.length)
        ({cur with batch := decide (b = 0x5d)}::fs) frames ids a work calls := by
  rw [Entered, if_pos admitted] at run
  obtain ⟨w, call, _, state, _, loop, _⟩ := run
  have small := Nat.lt_of_lt_of_le admitted.1 state.driver.data.directory.small
  have changed := ready.push (first := first) (size := wire.length) (p' := e.caller 11+first)
    entry space arena call.reader small
  have step := firstStep (e := e) (wire := wire) loop state.driver driver entry positive
  exact ⟨pushRAM e.v w m fs.length cur (e.caller 11+first) wire.length,
    changed, ⟨step,state⟩, changed.live⟩

/-- A denied call exits through the linked cleanup branch. For an admitted
    call, the continuation starts at the actual callee reader and inherits
    all caller frames. Its own scan starts at definition-relative depth zero. -/
theorem Steps.enter
    (rules : Batch.admitted fs.length e.dir.routines.length ⟨ids.length,ifs⟩ defn.peak →
      Steps svc ((e.model inv effects defs).routine effects defs fs.length id first live))
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (run : Entered e.text e.domain s e.v e.caller e.pc m e.site e.start e.owner l
      e.program e.dir.routines.length e.addr e.bytes work calls cur fs
      ⟨ids.length,ifs⟩ defn.peak b first wire.length)
    (driver : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (body : (e.dir.starts.2.zip e.dir.routines)[id]? = some (first,wire))
    (found : defs[id]? = some defn)
    (compiled : routineUsing Extensions.reader e.dir (first,wire) = some defn)
    (beginBody : Batch.admitted fs.length e.dir.routines.length ⟨ids.length,ifs⟩ defn.peak →
      (calleeReader cur first wire.length).rest e.program = wire →
      ∀ {a}, CallReady e lengths storage cursor callerRAM (calleeReader cur first wire.length)
        frames ids st a →
      AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
        e.dir.routines.length e.addr e.bytes (calleeReader cur first wire.length)
        ({cur with batch := decide (b = 0x5d)}::fs) frames ids a work calls →
      live (.root ids ifs) 0 wire st s) :
    ServiceRun svc (e.model inv effects defs) s
      (invokeFuel effects defs (e.dir.routines.length-fs.length) ids ifs id st)
      (live (.root ids ifs) wire.length []) := by
  by_cases admit : Batch.admitted fs.length e.dir.routines.length ⟨ids.length,ifs⟩ defn.peak
  · obtain ⟨_, after, walk⟩ := ready.start run driver entry space arena
      (routine_nonempty parsed body) admit
    exact (rules admit).activate found compiled
      admit (beginBody admit (calleeReader.unread parsed body) after walk)
  rw [invoke_admission found, if_neg admit]
  rw [Entered, if_neg admit] at run
  exact .reject ⟨m, run, ready.kept, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

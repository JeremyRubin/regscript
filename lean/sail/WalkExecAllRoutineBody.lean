import WalkExecAllActivate
import WalkExecAllCallReturn

/-! The driver tests for return before dispatching another opcode.
  Preserve the suspended reader and the registers hidden by the active
  mask until that test succeeds. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge Native.Execute

def RoutineEnd (e : Main) (lengths storage : Nat) (callerRAM : RAM)
    (f : Suspended) (fs : List Suspended) (frames : List Saved) (ids : List Nat)
    (st : State) (s : Cpu) :=
  ∃ m work calls cursor, ∃ (cur : Suspended), cur.pos = cur.len ∧ cur.depth = f.depth ∧
    AtLoop e.text e.domain s e.v e.caller e.pc m e.site e.owner ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur (f::fs) ∧
    CallReady e lengths storage cursor callerRAM cur frames ids st m

def RoutineBody (svc : Link.Services) (e : Main) (lengths storage : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) (fs : List Suspended) :=
  ∀ {id first wire defn cursor callerRAM f frames} {ids : List Nat} {st s a work calls},
    (e.dir.starts.2.zip e.dir.routines)[id]? = some (first,wire) →
    defs[id]? = some defn → routineUsing Extensions.reader e.dir (first,wire) = some defn →
    Batch.admitted fs.length e.dir.routines.length ⟨ids.length, ifs frames⟩ defn.peak →
    (∀ g ∈ fs, g.depth ≤ frames.length) →
    CallReady e lengths storage cursor callerRAM (calleeReader f first wire.length)
      frames ids st a →
    AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
      e.dir.routines.length e.addr e.bytes (calleeReader f first wire.length)
      (f::fs) frames ids a work calls →
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (execList (effects.callee id)
        (invokeFuel effects defs (e.dir.routines.length-(fs.length+1))) ids (ifs frames) st defn.code)
      (RoutineEnd e lengths storage callerRAM f fs frames ids)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

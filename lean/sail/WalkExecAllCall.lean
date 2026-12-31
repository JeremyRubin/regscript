import WalkExecAllSpecial
import WalkExecAllFlags
import WalkExecTarget
import WalkExecRecord

/-! From an arbitrary paid invocation, resolve the linked ID read,
  arity lookup, second BATCH debit and RESTORE mask setup. Keep the
  target's measured control depth for the argument loader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {k : Scope} {pos cursor fee : Nat} {b id arity kind : UInt8}
  {bs next rest : Bytes} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : Site} {policy take reader byte slice product bank : Nat} {atom : ReleaseControl.Atom}
  {args : List Arg}

def Selected (e : Main) (l : Site) (defs : List Routine) (k : Scope) (pos : Nat)
    (b id arity : UInt8) (bs : Bytes) (s : Cpu) (m : RAM) (work : Work) (calls : UInt32) :=
  AtArguments e.text e.domain s e.v e.caller e.pc m e.site e.start e.owner l e.program
    e.dir.routines.length e.addr e.bytes work calls
    (k.reader e.activation e.dir (pos+2) bs) e.activation.stack
    ⟨k.ids.length, k.ifs⟩ b id arity ∧
  Selection e.v m id arity ∧
  ∃ first wire defn, (e.dir.starts.2.zip e.dir.routines)[id.toNat]? = some (first,wire) ∧
    defs[id.toNat]? = some defn ∧ routineUsing Extensions.reader e.dir (first,wire) = some defn ∧
    Callee e.v m (e.caller 11) e.program e.dir.routines.length id.toNat first wire.length defn.peak

theorem Paid.call
    (paid : Paid e inv k pos b (id::bs) st s a z work calls cursor w)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (guard : Batch.Guard (loadLinked e.text 0) l)
    (invoke : Batch.Invoke e.text l) (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (ready : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (inputs : (arities e.dir)[id.toNat]? = some arity) (kind : IsCall b)
    (top : b = 0x5e → e.activation = .main) :
    ∃ m, BeforeArgs e.v m a ∧
      RecordResult e.text e.domain s e.v e.caller e.pc m e.site e.owner
        (Batch.unitCost work) (calls+1) b id (Selected e l defs k pos b id arity bs s) := by
  obtain ⟨m, changes, result⟩ :=
    paid.op.readCall code.layout code.driver guard invoke entry paid.frames.shared kind
  rw [if_neg (fun bad => bad.2 (by rw [top bad.1]; rfl))] at result
  obtain ⟨state, shared, out⟩ := result
  have before := changes.before.trans paid.writes
  have writes : ReadStep e.v m a := fun i sp pc fee => before i (by omega) pc fee
  obtain ⟨mem, data, recorded, table⟩ := paid.before.metadata.table defs ready
  obtain ⟨_, first, wire, defn, eq, body, summary, source⟩ :=
    preflightDecision.target decision parsed inputs
  rw [ready] at eq
  cases eq
  have rows := (writes.table entry).trans table
  obtain ⟨fields, target⟩ := data.routine parsed recorded rows inputs body summary
  have head := paid.before.head
  have arg := Suspended.rest_after head
  rw [Scope.afterByte head] at state shared out arg
  rw [Scope.afterByte arg] at state shared
  rw [(Scope.depths paid.before.root).1] at shared
  have choice : Batch.onWire false e.dir.routines.length
      ((k.reader e.activation e.dir (pos+1) (id::bs)).rest e.program) = .routine id := by
    rw [arg]
    simp [Batch.onWire, decideId, target.number]
  rw [choice] at out
  refine ⟨m, before, ?_⟩
  apply (DirectOutcome.record out code.layout code.driver execute entry state shared fields).map
  intro t budget number same args
  obtain ⟨selection, callee⟩ := data.routine parsed recorded (same.trans rows) inputs body summary
  exact ⟨args, selection, first, wire, defn, body, summary, source, callee⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

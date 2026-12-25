import WalkExecAllArgFirst
import WalkExecAllArgReady
import WalkExecAllRoutineBody
import WalkExecAllRecordRun

/-! Connect the first argument list to admission and the stack push.
  The depth induction supplies the callee's execution after admission. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge

variable {e : Main} {a z m : RAM} {w : Registers} {s : Cpu}
  {k : Scope} {pos lengths storage slots cursor fee policy : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest : Bytes} {l : Site} {reader word take writePC cell cursorPC helper : Nat}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {args : List Arg}

variable {svc : Link.Services}

def afterRecordReader (e : Main) (k : Scope) (pos : Nat) (b : UInt8) (bs rest : Bytes) :
    Suspended :=
  {(k.reader e.activation e.dir (pos+2) bs).afterArgs rest with batch := decide (b = 0x5d)}

def FirstReturned (e : Main) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (b id : UInt8) (bs rest : Bytes) (st : State) (a : RAM) (work : Work) (calls : UInt32)
    (result : State) (s : Cpu) :=
  ∃ m, BeforeArgs e.v m a ∧
    let next := recordRAM e b id m work calls
    (b = 0x5e → ∀ mask, e.dir.returns[id.toNat]? = some mask →
      readLE next 2 (e.v 2+10056) = 32767 ^^^ mask) ∧
    CallRegisters e.v next e.workspace e.width (recordState st b).registers ∧
    RoutineEnd e lengths storage next (afterRecordReader e k pos b bs rest)
      e.activation.stack (k.saved e.activation) k.ids result s

theorem Paid.invokeFirst
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (id::bs) st s a z
      work calls cursor w)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l word take)
    (advance : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (invoke : Batch.Invoke e.text l)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (routines : RoutineBody svc e lengths storage effects defs e.activation.stack)
    (lookup : (arities e.dir)[id.toNat]? = some arity)
    (read : ReleaseBatch.readArgs e.dir.cursorBanks.length arity.toNat bs = some (args, rest))
    (model : BankArgEffects (callEffects effects
      (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs))
    (width : e.width = 520) (funded : b = 0x5d → (dispatchState st).remaining ≠ 0)
    (start : Arguments e l defs k pos b id arity bs (dispatchState st) s a
      (Batch.unitCost work) (calls+1)) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (invokeRecord (callEffects effects
        (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs)
        e.dir.cursorBanks b id args (dispatchState st))
      (FirstReturned e lengths storage k pos b id bs rest (dispatchState st) a
        (Batch.unitCost work) (calls+1)) := by
  have loading := paid.loadFirst entry space constants arena code writer ops advance
    linked peek invoke parsed lookup read model width funded start
  apply loading.joinLoad
  intro loaded t result done
  obtain ⟨m, before, mask, regs, first, wire, defn, row, found, built, u, out, visit, writes,
    next, total, balance, budget, registers, banks, saved, entered⟩ := done
  have ready := paid.readyRecord (rest := rest) entry space model result before visit
    writes total balance budget registers banks saved
  change ServiceRun svc _ t
    (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)
      k.ids k.ifs id.toNat loaded) _
  rw [invoke_admission found]
  split
  · rename_i admitted
    obtain ⟨ram, active, walk⟩ :=
      ready.start entered code.driver entry space arena (routine_nonempty parsed row) admitted
    have same := (Scope.depths paid.before.root).1
    rw [← same] at admitted ⊢
    have run := routines (f := afterRecordReader e k pos b bs rest) row found built
      admitted (Scope.deep paid.before.root) active walk
    exact run.map fun post => ⟨m, before, mask, regs, post⟩
  rename_i denied
  rw [Entered, if_neg denied] at entered
  exact .reject ⟨out, entered, ready.kept, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

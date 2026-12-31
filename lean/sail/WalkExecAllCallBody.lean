import WalkExecAllBodies
import WalkExecAllFirstReturn
import WalkExecAllBatchReplay

/-! The first and subsequent records share the same routine executor.
  Resolve all argument loads, charges, admission checks and returns here. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge

variable {e : Main} {a z m : RAM} {w : Registers} {s : Cpu}
  {k : Scope} {pos lengths storage slots cursor fee policy : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest : Bytes} {l : Site} {reader take writePC cell cursorPC helper : Nat}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {args : List Arg}

structure RecordEffects (effects : ReleaseControl.Effects State) : Prop where
  arguments : ∀ call ids depth, BankArgEffects (callEffects effects call ids depth)
  restore : ∀ mask saved result, effects.restore mask saved result =
    {result with registers := fun r => if mask.testBit r.val then result.registers r else saved.registers r}

private theorem Records.bound {d : ReleaseControl.Directory} {next rest : Bytes} {more : List Call}
    (records : Records d next more rest) : rest.length ≤ next.length := by
  induction records with
  | stop => simp
  | call _ _ args _ ih =>
    exact Nat.le_trans ih (Nat.le_trans (args_suffix _ _ _ _ _ args).length_le (Nat.le_succ _))

theorem CallBody.ofRoutines {svc : Link.Services} {word : Nat}
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l word take)
    (advance : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (invoke : Batch.Invoke e.text l) (execute : Batch.Execute (loadLinked e.text 0) l)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (compiled : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (meter : UnitDispatch effects) (model : RecordEffects effects) (width : e.width = 520)
    (routines : RoutineBody svc e lengths storage effects defs e.activation.stack) :
    CallBody svc e lengths storage effects defs l := by
  intro k pos b id arity bs args next atom rest st s a z work calls cursor w
    lookup read after top paid funded start
  have first := paid.invokeFirst entry space constants arena code writer ops advance linked peek
    invoke parsed routines lookup read (model.arguments _ _ _) width funded start
  apply after.run meter first
  · intro direct result t done
    subst b
    cases after
    exact .done (done.direct paid code.driver entry space arena read)
  · intro restore mask found result t done
    subst b
    cases after
    rw [model.restore]
    exact .done (done.restore paid code.driver entry space arena read found (top rfl))
  intro batch more records result t done
  subst b
  obtain ⟨m, before, _, _, finished⟩ := done
  let pos' := pos+1+(id::bs).length-rest.length
  have limit : (afterRecordReader e k pos 0x5d bs next).len = pos'+rest.length := by
    have := records.bound
    have := (args_suffix _ _ _ _ _ read).length_le
    change pos+2+bs.length = pos'+rest.length
    simp only [pos', List.length_cons]
    omega
  have caller := recordRAM.saved entry space before paid.data.2.«protected» (b := 0x5d) (by decide)
    id (Batch.unitCost work) (calls+1)
  have pending := finished.batchPending code.driver entry space arena rfl
    (show (afterRecordReader e k pos 0x5d bs next).first = (e.activation.origin e.dir) from rfl)
    limit (paid.afterRecord read) caller.empty
  exact pending.replay records routines code.driver execute entry space constants arena writer ops
    advance linked peek invoke decision parsed compiled meter (model.arguments _ _ _)
    width caller paid.before.root paid.data.1

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

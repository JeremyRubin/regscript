import WalkExecAllBatchEnter
import WalkExecAllRoutineBody

/-! Each later record receives the caller's remaining depth allowance.
    A refused invocation terminates the whole batch before execution. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge Native.Execute

variable {svc : Link.Services} {e : Main} {lengths storage cursor fee slots : Nat}
  {callerRAM m : RAM} {s : Cpu} {calls : UInt32} {st : State} {id arity : UInt8} {rest : Bytes}
  {cur : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat}
  {defs : List Routine} {effects : ReleaseControl.Effects State} {work : Work}
  {l : Site} {reader take writePC cell cursorPC helper : Nat} {args : List Arg}

theorem BatchLoaded.activate
    (loaded : BatchLoaded e lengths storage cursor callerRAM defs cur fs frames ids id rest calls st s)
    (body : RoutineBody svc e lengths storage effects defs fs)
    (depths : ∀ g ∈ fs, g.depth ≤ frames.length) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (invokeFuel effects defs (e.dir.routines.length-fs.length) ids (ifs frames) id.toNat st)
      (RoutineEnd e lengths storage callerRAM {cur.afterArgs rest with batch := true} fs frames ids) := by
  obtain ⟨work, first, wire, defn, row, found, compiled, enter⟩ := loaded
  rw [invoke_admission found]
  unfold BatchEntered at enter
  split at enter
  · rename_i admit
    rw [if_pos admit]
    obtain ⟨a, ready, walk⟩ := enter
    exact body row found compiled admit depths ready walk
  rename_i refused
  rw [if_neg refused]
  exact .reject enter

theorem BatchPaid.step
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
    (model : BankArgEffects (callEffects effects
      (invokeFuel effects defs (e.dir.routines.length-fs.length)) ids (ifs frames)))
    (limit : arity.toNat ≤ 15) (width : e.width = 520)
    (driver : DriverCode e.text e.site e.start l) (invoke : Batch.Invoke e.text l)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (body : RoutineBody svc e lengths storage effects defs fs)
    (depths : ∀ g ∈ fs, g.depth ≤ frames.length) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((loadArgs (callEffects effects (invokeFuel effects defs (e.dir.routines.length-fs.length))
        ids (ifs frames)) e.dir.cursorBanks args 0 st).bind
        (invokeFuel effects defs (e.dir.routines.length-fs.length) ids (ifs frames) id.toNat))
      (RoutineEnd e lengths storage callerRAM {cur.afterArgs rest with batch := true} fs frames ids) := by
  have load := paid.load (inv := invariant e (Cells e lengths storage)) (opsModel := effects)
    entry space constants arena writer ops advance linked peek read model limit width
    driver invoke parsed
  exact load.services.bind fun loaded => loaded.activate body depths

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

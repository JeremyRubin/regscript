import RegScript.Nano.Control.AtomBytes
import RegScript.Nano.Mounted.Condition
import RegScript.Nano.Mounted.Routine

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open MountedScan PresentedExecution TapeWalk TapeRefinement ProgramTokens ReleaseControl ControlBranch CandidateProbe

private abbrev cs := RawSpend.cells
abbrev mountedArms (s : PresentedFrame.Shape) (extra : Nat) (arms : Handlers (M s extra)) :=
  PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra arms)

/-- Standalone calls and batch records enter the same admitted span.
The induction hypothesis covers every earlier routine at the smaller fuel. -/
theorem runTarget (i : Input s extra) (main : i.borrowed=none)
    (arms : Handlers (M s extra)) (host : ReleaseMachine.Host) (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (value : i.directory=plan.materialize (live.map UInt8.toFin))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s i.admission) (plan,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (defs : List Routine) (found : (i.directory.starts.2.zip i.directory.routines).mapM (ReleaseControl.routine i.directory)=some defs)
    (regular : ScanDefinitions.decision i.directory=some false)
    (fuel : Nat) (refs : Ordinals (M s extra)) (os : List Nat) (ifs : Nat)
    (limit : refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit)
    (leaf : ∀ n, fuel=n+1 → ∀ span ∈ plan.routines,
      Operations i (mountedArms s extra arms) true span.start (TapeWalk.invoke (ports s extra) (mountedArms s extra arms) n)
        (TapeInvocation.relative span.start (MountedRelease.atBase host i.directory span.start))
        (ReleaseControl.invokeFuel (MountedRelease.effects host i.directory) defs n))
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (id : Nat) (h : holds i refs os f st)
    (active : id<i.directory.routines.length) :
    Option.Rel (holds i refs os)
      (eval (TapeWalk.invoke (ports s extra) (mountedArms s extra arms) fuel refs ifs id) f)
      (ReleaseControl.invokeFuel (MountedRelease.effects host i.directory) defs fuel os ifs id st) := by
  cases fuel with
  | zero => exact .none
  | succ n =>
    have count : i.directory.routines.length=plan.routines.length := by simp [value,DirectorySpans.Plan.materialize]
    have cap : i.directory.routines.length≤255 := count ▸ Nat.le_trans (ScanBounds.directory _ _ _ parsed).routines (Nat.min_le_right _ _)
    have inPlan : id<plan.routines.length := count ▸ active
    let selected : Fin 255 := ⟨id,by omega⟩
    rw [←correct]
    obtain ⟨_,_,rec⟩ := h.1.record
    apply MountedRoutine.invoke s 64 cs (workspace extra) (by decide) (handlers s cs extra arms) f i.admission live plan cost defs n
      (MountedRelease.effects host i.directory) (holds i) selected inPlan refs os ifs st h rec.2 report parsed limit
    · simpa only [←value] using found
    · simp only [←value]
      rw [MountedRelease.callee_eq host _ _ _ value id inPlan]
      have safe : BorrowedSafe i := by intro slot use;rw [main] at use;contradiction
      have condition : ConditionSafe i := by intro slot use;rw [main] at use;contradiction
      exact assemble i _ true plan.routines[id].start _ _ _ regular
        (chargedSteps i safe condition arms true plan.routines[id].start _ host _ (leaf n rfl _ (List.getElem_mem ..)))

end RegScript.NanoBase.MountedTrace

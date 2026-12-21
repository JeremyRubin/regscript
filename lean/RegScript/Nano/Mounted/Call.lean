import RegScript.Nano.Control.AtomBytes
import RegScript.Nano.Mounted.Condition
import RegScript.Nano.Mounted.Routine

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open MountedScan PresentedExecution TapeWalk TapeRefinement ProgramTokens ReleaseControl ControlBranch CandidateProbe

private abbrev cs := RawSpend.cells
abbrev mountedArms (s : PresentedFrame.Shape) (extra : Nat) (arms : Handlers (M s extra)) :=
  PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra arms)

private theorem wirePins (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (pc len : Nat) (wire : Bytes)
    (part : (((registers s i.admission).bytes.toList).drop pc).take len=wire) :
    ∀ j (fit : j<wire.length),octet f ((ports s extra).bytes (pc+j))=wire[j] := by
  obtain ⟨_,_,rec⟩ := h.1.record
  exact prefixAt s extra f i.admission rec.2 pc len wire [] (by simpa using part)

theorem nestedCall (i : Input s extra) (ops : Arms (M s extra)) (e : Effects ReleaseMachine.State)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st) (pc len w ifs id : Nat)
    (tok : reader i pc len refs.length=.atom w (.call id)) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) ops true (fun _ _ _ => reject) pc w refs ifs) f)
      (runAtom e (fun _ _ _ _ => none) os ifs pc st (.call id)) := by
  obtain ⟨_,wire,part⟩ := TapeBytes.callPrefix _ _ _ _ _ _ _ tok
  have pins := wirePins i refs os f st h pc len _ part
  rw [TapeBytes.nestedCall (ports s extra) ops _ pc w refs ifs f ⟨pins 0 (by simp),pins 1 (by simp)⟩]
  exact .none

theorem nestedBatch (i : Input s extra) (ops : Arms (M s extra)) (e : Effects ReleaseMachine.State)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st)
    (pc len w ifs : Nat) (b : ReleaseBatch.Batch) (tok : reader i pc len refs.length=.atom w (.batch b)) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) ops true (fun _ _ _ => reject) pc w refs ifs) f)
      (runAtom e (fun _ _ _ _ => none) os ifs pc st (.batch b)) := by
  obtain ⟨wire,rest,part,decoded,_,_⟩ := TapeBytes.batchPrefix _ _ _ _ _ _ _ tok
  have pins := wirePins i refs os f st h pc len _ part
  rw [TapeBytes.batch (ports s extra) ops true _ pc w refs ifs f ⟨pins 0 (by simp),pins 1 (by simp)⟩,if_pos rfl,runAtom,
      ReleaseBatch.disabled _ _ _ (ReleaseBatch.read_nonempty decoded) (by intros;rfl)]
  exact .none

/-- Decode the canonical routine ID from retained program pins and enter
its admitted directory interval on the same physical machine. -/
theorem mainCall (i : Input s extra) (safe : BorrowedSafe i) (conditionSafe : ConditionSafe i)
    (arms : Handlers (M s extra)) (host : ReleaseMachine.Host) (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (value : i.directory=plan.materialize (live.map UInt8.toFin))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s i.admission) (plan,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (defs : List Routine) (found : i.directory.routines.mapM (ReleaseControl.routine i.directory)=some defs)
    (regular : ProgramFrame.accepted (ReleaseControl.scan i.directory false i.directory.main)=some false)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st)
    (pc len w ifs id : Nat) (limit : refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit)
    (tok : reader i pc len refs.length=.atom w (.call id))
    (leaf : ∀ (span : DirectorySpans.Span), span∈plan.routines →
      Operations i (mountedArms s extra arms) true span.start (fun _ _ _ => reject)
        (TapeInvocation.relative span.start (MountedRelease.atBase host i.directory span.start)) (fun _ _ _ _ => none)) :
    let ops := mountedArms s extra arms
    let pins := ports s extra
    let e := MountedRelease.effects host i.directory
    Option.Rel (holds i refs os) (eval (atom pins ops false (TapeWalk.invoke pins ops) pc w refs ifs) f)
      (ReleaseControl.invoke e defs os ifs id st) := by
  dsimp only
  obtain ⟨active,wire,part⟩ := TapeBytes.callPrefix _ _ _ _ _ _ _ tok
  have count : i.directory.routines.length=plan.routines.length := by simp [value,DirectorySpans.Plan.materialize]
  have cap : i.directory.routines.length≤255 := count ▸ Nat.le_trans (ScanBounds.directory _ _ _ parsed).routines (Nat.min_le_right _ _)
  have inPlan : id<plan.routines.length := count ▸ active
  let selected : Fin 255 := ⟨id,by omega⟩
  have pins := wirePins i refs os f st h pc len _ part
  rw [TapeCall.select _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap part tok pins,←correct]
  obtain ⟨_,_,rec⟩ := h.1.record
  apply MountedRoutine.invoke s 64 cs (workspace extra) (by decide) (handlers s cs extra arms) f i.admission live plan cost defs
    (MountedRelease.effects host i.directory) (holds i) selected inPlan refs os ifs st h rec.2 report parsed limit
  · simpa only [←value] using found
  · simp only [←value]
    rw [MountedRelease.callee_eq host _ _ _ value id inPlan]
    exact assemble i _ true plan.routines[id].start _ _ _ regular
      (chargedSteps i safe conditionSafe arms true plan.routines[id].start _ host _ (leaf _ (List.getElem_mem ..)))

end RegScript.NanoBase.MountedTrace

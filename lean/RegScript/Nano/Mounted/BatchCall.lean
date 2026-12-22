import RegScript.Nano.Mounted.BatchData
import RegScript.Nano.Batch.Borrow

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ReleaseControl PresentedExecution TapeWalk TapeRefinement CursorState ControlBranch WalkBatch CandidateProbe MountedScan OperandFrame
private abbrev cs := RawSpend.cells

abbrev visitInput (i : Input s extra) : Input s extra :=
  {i with borrowed := some (visitOrdinal (batchPorts s extra).scratch)}

private theorem toVisit (i : Input s extra) (main : i.borrowed=none) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (ord : Nat) (value : Register.ordinal.read (batchPorts s extra) f=ord) :
    let slot := visitOrdinal (batchPorts s extra).scratch
    holds (visitInput i) (.index slot::refs) (ord::os) f st := by
  let slot := visitOrdinal (batchPorts s extra).scratch
  let w := workspace extra
  have scope_ := h.2.2
  rw [main] at scope_
  have state := h.1
  constructor
  · exact ⟨state.record,state.values,state.fits,state.counters,state.room,state.atStream,state.stream,state.context,state.overflow⟩
  · refine ⟨.cons (visitCursor s 64 cs w) (fun j _ => visitField s 64 cs w (162+8*j.val) 8 _) ?_ ?_ h.2.1, scope_.borrow slot⟩
    · rw [←value];exact (bits (slot.get f)).isLt
    · funext j;rw [←value];exact (number_bit f slot.pin j).symm

private theorem fromVisit (i : Input s extra) (refs os) (ord : Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (scope : Scoped (ports s extra) i.borrowed refs)
    (h : holds (visitInput i) (.index (visitOrdinal (batchPorts s extra).scratch)::refs) (ord::os) f st) :
    holds i refs os f st := by
  have v := h.1
  exact ⟨⟨v.record,v.values,v.fits,v.counters,v.room,v.atStream,v.stream,v.context,v.overflow⟩,h.2.1.leave.1,scope⟩

private theorem mapResult {x : Option α} {y : Option β} (h : Option.Rel r x y) (imp : ∀ a b,r a b → q a b) : Option.Rel q x y := by
  cases h with | none => exact .none | some h => exact .some (imp _ _ h)

theorem batchCall (i : Input s extra) (main : i.borrowed=none) (arms : Handlers (M s extra)) (host : ReleaseMachine.Host)
    (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat) (value : i.directory=plan.materialize (live.map UInt8.toFin))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s i.admission) (plan,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (defs : List Routine) (found : i.directory.routines.mapM (ReleaseControl.routine i.directory)=some defs)
    (regular : ProgramFrame.accepted (ReleaseControl.scan i.directory false i.directory.main)=some false)
    (refs os) (ifs : Nat) (limit : refs.length<RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit)
    (leaf : ∀ span∈plan.routines,Operations (visitInput i) (mountedArms s extra arms) true span.start (fun _ _ _ => reject)
      (TapeInvocation.relative span.start (MountedRelease.atBase host i.directory span.start)) (fun _ _ _ _ => none))
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (id ord : Nat) (held : holds i refs os f st)
    (idOk : id<i.directory.routines.length) (current : Register.ordinal.read (batchPorts s extra) f=ord) :
    let slot := visitOrdinal (batchPorts s extra).scratch
    Option.Rel (holds i refs os) (eval (TapeWalk.invoke (ports s extra) (mountedArms s extra arms) (.index slot::refs) ifs id) f)
      (ReleaseControl.invoke (MountedRelease.effects host i.directory) defs (ord::os) ifs id st) := by
  let v := visitInput i
  let slot := visitOrdinal (batchPorts s extra).scratch
  have safe : BorrowedSafe v := by intro a h;cases h;exact visitMeter s 64 cs (workspace extra)
  have cond : ConditionSafe v := by intro a h;cases h;exact visitCondition s 64 cs (workspace extra)
  have count : i.directory.routines.length=plan.routines.length := by simp [value,DirectorySpans.Plan.materialize]
  have bound := (ScanBounds.directory _ _ _ parsed).routines
  let selected : Fin 255 := ⟨id,by omega⟩
  have inPlan : id<plan.routines.length := by omega
  obtain ⟨_,_,records⟩ := held.1.record
  dsimp only;rw [←correct]
  apply mapResult (r:=holds v (.index slot::refs) (ord::os)) (imp:=fun g t h => fromVisit i refs os ord g t held.2.2 h)
  apply MountedRoutine.invoke s 64 cs (workspace extra) (by decide) (handlers s cs extra arms) f i.admission live plan cost defs
    (MountedRelease.effects host i.directory) (holds v) selected inPlan (.index slot::refs) (ord::os) ifs st
    (toVisit i main refs os f st held ord current) records.2 report parsed ⟨by simp;omega,limit.2⟩
  · simpa only [←value] using found
  · simp only [←value]
    rw [MountedRelease.callee_eq host _ _ _ value id inPlan]
    exact assemble v _ true plan.routines[id].start _ _ _ regular
      (chargedSteps v safe cond arms true plan.routines[id].start _ host _ (leaf _ (List.getElem_mem ..)))

end RegScript.NanoBase.MountedTrace

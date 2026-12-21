import RegScript.Nano.Mounted.BatchCall

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ReleaseControl PresentedExecution TapeWalk TapeRefinement ControlBranch WalkBatch CandidateProbe MountedScan
private abbrev cs := RawSpend.cells

private theorem wireSection (code wire : Bytes) (pc len : Nat) (slice : (code.drop pc).take len=176::62::wire) :
    Section code (pc+2) wire := by
  have extent := congrArg List.length slice
  simp only [List.length_take,List.length_drop,List.length_cons] at extent
  have pcOk : pc≤code.length := by omega
  refine ⟨code.take pc++[176,62],(code.drop pc).drop len,by simp [Nat.min_eq_left pcOk],?_⟩
  calc
    code = code.take pc++(code.drop pc).take len++(code.drop pc).drop len := by rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    _ = _ := by rw [slice];simp [List.append_assoc]

/-- The mounted BATCH atom uses the admitted schedule and directory.
Only the already-entered routine instructions are delegated to the
same recursive execution contract as a direct CALL. -/
theorem mainBatch (i : Input s extra) (main : i.borrowed=none) (arms : Handlers (M s extra)) (host : ReleaseMachine.Host)
    (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat) (value : i.directory=plan.materialize (live.map UInt8.toFin))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s i.admission) (plan,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (defs : List Routine) (found : i.directory.routines.mapM (ReleaseControl.routine i.directory)=some defs)
    (regular : ProgramFrame.accepted (ReleaseControl.scan i.directory false i.directory.main)=some false)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st)
    (pc len width ifs : Nat) (b : ReleaseBatch.Batch) (limit : refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit)
    (tok : reader i pc len refs.length=.atom width (.batch b))
    (leaf : ∀ span∈plan.routines,Operations (visitInput i) (mountedArms s extra arms) true span.start (fun _ _ _ => reject)
      (TapeInvocation.relative span.start (MountedRelease.atBase host i.directory span.start)) (fun _ _ _ _ => none)) :
    let p := ports s extra
    let e := MountedRelease.effects host i.directory
    let ops := mountedArms s extra arms
    Option.Rel (holds i refs os) (eval (atom p ops false (TapeWalk.invoke p ops) pc width refs ifs) f)
      (runAtom e (ReleaseControl.invoke e defs) os ifs pc st (.batch b)) := by
  dsimp only
  obtain ⟨wire,rest,v,part,_,planned,decoded,physical⟩ := batchEntry i arms refs os f st h live plan cost value parsed report pc len width ifs b tok
  rw [physical]
  let code := (registers s i.admission).bytes.toList
  have portion := wireSection code wire pc len part
  have deep := (TapeBytes.batchPrefix _ _ _ _ _ _ _ tok)
  obtain ⟨_,_,_,_,_,room⟩ := deep
  have count : i.directory.routines.length=plan.routines.length := by simp [value,DirectorySpans.Plan.materialize]
  have bound : i.directory.routines.length≤255 := count ▸ Nat.le_trans (ScanBounds.directory _ _ _ parsed).routines (Nat.min_le_right _ _)
  let ops := mountedArms s extra arms
  let e := batchEffects host i.directory defs os ifs
  let p := batchPorts s extra
  have model := batchRuntime i main defs host ops refs os ifs bound
    (batchCall i main arms host live plan cost value report parsed defs found regular refs os ifs ⟨room,limit.2⟩ leaf)
  apply Runtime.framedExecute p _ _ e _ _ model _ _ _ b v code wire f st h portion _ _ planned decoded
  · have length : code.length=PresentedScan.cap s := Vector.length_toList
    have high : PresentedScan.cap s≤4000000 := Nat.min_le_left ..
    have within := portion.extent
    omega
  · intro g t held j inside bit
    obtain ⟨_,_,record⟩ := held.1.record
    have cap : j<PresentedScan.cap s := by simpa [code] using inside
    have byte := TapeBytes.byte s 64 cs (workspace extra) g i.admission record.2 j cap
    change g ((ports s extra).bytes j bit)=_
    rw [← octet_at g ((ports s extra).bytes j) bit,byte]
    rfl

end RegScript.NanoBase.MountedTrace

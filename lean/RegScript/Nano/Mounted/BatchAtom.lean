import RegScript.Nano.Mounted.BatchCall

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace RegScript.NanoBase.MountedTrace
open ReleaseControl PresentedExecution TapeWalk TapeRefinement ControlBranch WalkBatch CandidateProbe MountedScan
private abbrev cs := RawSpend.cells

private theorem wireSection (code wire : Bytes) (pc len : Nat) (h : UInt8) (slice : (code.drop pc).take len=h::wire) :
    Section code (pc+1) wire := by
  have extent := congrArg List.length slice
  simp only [List.length_take,List.length_drop,List.length_cons] at extent
  have pcOk : pc≤code.length := by omega
  refine ⟨code.take pc++[h],(code.drop pc).drop len,by simp [Nat.min_eq_left pcOk],?_⟩
  calc
    code = code.take pc++(code.drop pc).take len++(code.drop pc).drop len := by rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    _ = _ := by rw [slice];simp [List.append_assoc]

/-- A CALL and each BATCH record execute from their own bounded byte
window. The callee receives the current loop stack and the smaller
invocation budget, including during nested execution. -/
theorem runCalls (i : Input s extra) (main : i.borrowed=none)
    (arms : Handlers (M s extra)) (host : ReleaseMachine.Host) (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (value : i.directory=plan.materialize (live.map UInt8.toFin))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s i.admission) (plan,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (defs : List Routine) (found : (i.directory.starts.2.zip i.directory.routines).mapM (ReleaseControl.routine i.directory)=some defs)
    (regular : ScanDefinitions.decision i.directory=some false)
    (nested : Bool) (fuel : Nat) (refs : Ordinals (M s extra)) (os : List Nat)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st)
    (pc len width ifs : Nat) (op : Atom)
    (kind : (∃ dir,op=.call dir) ∨ ∃ b,op=.batch b)
    (limit : refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit)
    (tok : reader i pc len refs.length=.atom width op)
    (leaf : ∀ n, fuel=n+1 → ∀ span ∈ plan.routines,
      Operations i (mountedArms s extra arms) true span.start (TapeWalk.invoke (ports s extra) (mountedArms s extra arms) n)
        (TapeInvocation.relative span.start (MountedRelease.atBase host i.directory span.start))
        (ReleaseControl.invokeFuel (MountedRelease.effects host i.directory) defs n)) :
    let ops := mountedArms s extra arms
    let pins := ports s extra
    let e := MountedRelease.effects host i.directory
    Option.Rel (holds i refs os) (eval (atom pins ops nested (TapeWalk.invoke pins ops fuel) pc width refs ifs) f)
        (runAtom e (ReleaseControl.invokeFuel e defs fuel) os ifs pc st op) := by
  let ops := mountedArms s extra arms
  let pins := ports s extra
  let e := MountedRelease.effects host i.directory
  let invoke := ReleaseControl.invokeFuel e defs fuel
  let call := TapeWalk.invoke pins ops fuel
  have ready := callRows i live plan cost value report refs os
  have active := validRows i live plan cost value parsed
  have runtime := batchRuntime i main host refs os ifs active ready (call refs ifs) invoke
    (runTarget i main arms host live plan cost value report parsed defs found regular fuel refs os ifs limit leaf)
  have header (tag : UInt8) (wire : Bytes) (part : ((batchCode i).drop pc).take len=tag::wire) :
      octet f (pins.bytes pc)=tag := by
    obtain ⟨_,_,rec⟩ := h.1.record
    exact prefixAt s extra f i.admission rec.2 pc len (tag::wire) [] (by simpa using part) 0 (by simp)
  dsimp only
  rcases kind with ⟨dir,rfl⟩ | ⟨b,rfl⟩
  · obtain ⟨_,tag,wire,rest,part,head,_,policy,banks,_,decoded,size⟩ := TapeBytes.callPrefix _ _ _ _ _ _ _ tok
    have accepted : tag=92 ∨ tag=93 ∨ tag=94 := head.imp_right Or.inr
    rw [TapeCall.select _ _ _ _ _ _ _ _ _ _ (header tag wire part) accepted,runAtom]
    exact Runtime.direct e invoke os ifs runtime f st h pc width wire rest dir tag head
      (wireSection _ _ _ _ _ part) decoded banks policy size (restoreResults i main host refs os f st h (ready f st h))
  · obtain ⟨wire,rest,part,decoded,size⟩ := TapeBytes.batchPrefix _ _ _ _ _ _ _ tok
    rw [TapeCall.select _ _ _ _ _ _ _ _ _ _ (header 93 wire part) (.inr (.inl rfl)),runAtom]
    exact runtime.batch _ f st h pc width wire rest b (wireSection _ _ _ _ _ part) decoded size

end RegScript.NanoBase.MountedTrace

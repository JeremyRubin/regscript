import RegScript.Nano.Mounted.Condition

namespace RegScript.NanoBase.MountedTrace
open PresentedExecution MountedScan MountedSeed OperandFrame ReleaseControl TapeWalk

/-- Compare the funded physical verifier directly to the release
interpreter. The directory, scan, bank/register installation, initial
meter, cursor, loops and stream checks are all discharged here. -/
theorem funded (s : PresentedFrame.Shape) (extra : Nat) (arms : Handlers (M s extra)) (f : Frame (M s extra))
    (a : Frame (PresentedAdmission.size s)) (live stream : Bytes) (streamSize : stream.length=s.stream)
    (plan : DirectorySpans.Plan) (cost : Nat) (paid : PooledEntry.Receipt) (entry : Frame (PresentedScan.size s))
    (host : ReleaseMachine.Host) (available : Nat) (context : Frame extra → CSource.Sighash.Cache → VM.Domain → Prop)
    (prepared : run (PresentedScan.prepare s) ((scan s extra).get f)=some entry)
    (retained : (PresentedScan.retained s).get entry=a)
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s a) (plan,cost))
    (paidOk : EntryProgram.unpack (CandidateProbe.bits ((PresentedAdmission.receipt s).get a))=some paid)
    (budget : cost≤available) (balance : paid.remaining.toNat=available-cost)
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 RawSpend.cells).bank id).slots j
      (store s extra).get f (cell.pin OperandFrame.live)=false)
    (init : ∀ g, MountedExecution.enter s extra f=some g → context ((PresentedExecution.extension s RawSpend.cells extra).get g) (initial plan stream paid).cache (initial plan stream paid).curve)
    (steps : let d := plan.materialize (live.map UInt8.toFin)
      let i : Input s extra := ⟨a,d,stream,streamSize,context,none⟩
      let e := MountedRelease.effects {host with program := live} d
      let ops := PresentedWalk.arms s 64 RawSpend.cells (workspace extra) (by decide) (handlers s RawSpend.cells extra arms)
      ∀ defs, (d.starts.2.zip d.routines).mapM (ReleaseControl.routine d)=some defs →
        ScanDefinitions.decision d=some false →
        Operations i ops false plan.main.start (TapeWalk.invoke (ports s extra) ops defs.length) (TapeInvocation.relative plan.main.start e) (ReleaseControl.invoke e defs)) :
    let i : Input s extra := ⟨a,plan.materialize (live.map UInt8.toFin),stream,streamSize,context,none⟩
    Option.Rel (holds i [] []) (run (PresentedExecution.execute s RawSpend.cells extra arms) f)
      (ReleaseInterpreter.run host live stream available) := by
  let d := plan.materialize (live.map UInt8.toFin)
  let i : Input s extra := ⟨a,d,stream,streamSize,context,none⟩
  apply MountedExecution.funded s extra arms f a live stream plan cost paid entry host available (holds i)
    prepared retained parsed report paidOk budget balance empty
  · dsimp only
    intro g early reached accepted ready installed
    exact start i plan paid g early accepted ready rfl installed (init g reached)
  · exact exhausted i
  · dsimp only
    intro defs found ordinary
    have safe : BorrowedSafe i := by intro cell h;contradiction
    exact assemble i _ false plan.main.start _ _ _ ordinary
      (chargedSteps i safe (by intro cell h;contradiction) arms false plan.main.start _ {host with program := live} _ (steps defs found ordinary))

end RegScript.NanoBase.MountedTrace

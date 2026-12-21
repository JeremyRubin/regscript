import RegScript.Nano.Mounted.Execution

namespace RegScript.NanoBase.MountedTerminal
open MountedScan MountedSeed PresentedExecution DirectorySpans TapeWalk ReleaseControl OperandFrame CandidateProbe

private abbrev cs := RawSpend.cells
private abbrev M (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.size s 64 cs (workspace extra)

private theorem confirmed (v : BitVec 65) (paid : PooledEntry.Receipt) (ok : EntryProgram.unpack v=some paid) :
    FinalReceipt.observation v (ExecMeter.encode ⟨paid.remaining,0,0,0⟩) false=⟨true,paid.remaining,paid⟩ := by
  unfold EntryProgram.unpack at ok
  split at ok
  · rename_i yes;cases ok
    simp [FinalReceipt.observation,yes,ExecMeter.unpack_encode]
  · contradiction

private theorem outputs (s : PresentedFrame.Shape) (extra : Nat) (a : Frame (PresentedAdmission.size s))
    (plan : DirectorySpans.Plan) (stream : Bytes) (paid : PooledEntry.Receipt) (g : Frame (M s extra))
    (kept : (PresentedScan.retained s).get ((scan s extra).get g)=a)
    (ready : Initially s extra plan stream paid g)
    (funded : EntryProgram.unpack (bits ((PresentedAdmission.receipt s).get a))=some paid) :
    let p := PresentedExecution.receipt s cs extra
    FinalReceipt.observation (bits (fun i => g (p.entry i))) (bits (fun i => g (p.counters i))) (g p.overflow)=
      ⟨true,paid.remaining,paid⟩ := by
  have budget : (PresentedWalk.receipt s 64 cs (workspace extra)).get g = (PresentedAdmission.receipt s).get a :=
    congrArg (PresentedAdmission.receipt s).get kept
  have money : bits ((PresentedWalk.counters s 64 cs (workspace extra)).get g)=ExecMeter.encode ⟨paid.remaining,0,0,0⟩ :=
    BitVec.eq_of_getLsbD_eq fun i h => (bits_at _ ⟨i,h⟩).trans (congrFun ready.meter ⟨i,h⟩)
  change FinalReceipt.observation (bits ((PresentedWalk.receipt s 64 cs (workspace extra)).get g))
    (bits ((PresentedWalk.counters s 64 cs (workspace extra)).get g)) (g (PresentedWalk.zero s 64 cs (workspace extra)))=_
  rw [budget,money,ready.overflow];exact confirmed _ _ funded

private theorem matchedNone {r : α → β → Prop} {x : Option α} (h : Option.Rel r x none) : x=none := by cases h; rfl

private theorem matchedSome {r : α → β → Prop} {x : Option α} {b : β} (h : Option.Rel r x (some b)) :
    ∃ f, x=some f ∧ r f b := by cases h with | some rel => exact ⟨_,rfl,rel⟩

def decision (d : Directory) :=
  (d.routines.mapM (ReleaseControl.routine d)).bind fun _ => ProgramFrame.accepted (ReleaseControl.scan d false d.main)

/-- An invalid definition or main yields the public zero observation.
Early SUCCESS returns exactly the pooled receipt on all 161 output pins,
regardless of the ordinary handlers or the unused witness stream. -/
theorem receipt (s : PresentedFrame.Shape) (extra : Nat) (arms : Handlers (M s extra)) (f : Frame (M s extra))
    (a : Frame (PresentedAdmission.size s)) (live stream : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (paid : PooledEntry.Receipt) (entry : Frame (PresentedScan.size s))
    (prepared : run (PresentedScan.prepare s) ((scan s extra).get f)=some entry)
    (retained : (PresentedScan.retained s).get entry=a)
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s a) (plan,cost))
    (paidOk : EntryProgram.unpack (bits ((PresentedAdmission.receipt s).get a))=some paid)
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 cs).bank id).slots j
      (store s extra).get f (cell.pin OperandFrame.live)=false)
    (terminal : decision (plan.materialize (live.map UInt8.toFin))≠some false) :
    FinalReceipt.observe (run (PresentedExecution.body s cs extra arms) ((FinalReceipt.input _).put (fun _ => false) f))=
      if decision (plan.materialize (live.map UInt8.toFin))=some true then ⟨true,paid.remaining,paid⟩ else CSource.ReleasePublic.zero := by
  have pre := MountedExecution.start s extra f a live stream plan cost paid entry prepared retained parsed report paidOk empty
  let status := decision (plan.materialize (live.map UInt8.toFin))
  change Option.Rel _ _ status at pre
  change _=if status=some true then _ else _
  change status≠some false at terminal
  rw [PresentedExecution.body,FinalReceipt.close_eq,Layout.get_put,MountedExecution.enter_eq]
  cases out : status with
  | none => rw [out] at pre;rw [matchedNone pre];rfl
  | some early =>
    cases early with
    | false => contradiction
    | true =>
      rw [out] at pre
      obtain ⟨g,ran,record,initial⟩ := matchedSome pre
      have flag : g ((PresentedWalk.pins s 64 cs (workspace extra)).main.pin (ProgramFrame.stopPin (PresentedScan.cap s)))=true :=
        (congrFun record.1 (ProgramFrame.stopPin _)).trans (ProgramFrame.checked_stop ..)
      rw [ran,Option.bind_some,PresentedWalk.execute,TapeMain.marker _ _ _ _ _ flag]
      exact outputs s extra a plan stream paid g record.2 initial paidOk

end RegScript.NanoBase.MountedTerminal

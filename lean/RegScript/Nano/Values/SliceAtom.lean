import RegScript.Nano.Values.SliceValue

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkFields
private abbrev cs := RawSpend.cells

inductive SliceArgs (h : UInt8) : Bytes → Prop where
  | short (raw : Bytes) (spec : ReleaseSliceFields.Fields) (family : h.toNat/16=3)
      (size : raw.length=3) (decoded : ReleaseSliceFields.decode .short raw=some spec) :
      SliceArgs h raw
  | extended (k : UInt8) (raw : Bytes) (form : ReleaseSliceFields.Form) (spec : ReleaseSliceFields.Fields)
      (family : h.toNat/16=11) (selected : ReleaseSliceFields.policyForm k=some form)
      (size : raw.length=ReleaseSliceFields.size form) (decoded : ReleaseSliceFields.decode form raw=some spec) :
      SliceArgs h (k::raw)

private theorem fields (i : Input s extra) (regions : BorrowedRegions i) (e : ReleaseHost.Envelope)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (input : DirectoryMachine.Input (MountedScan.registers s i.admission) (e.program.map UInt8.toFin))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pos : Positioned (ports s extra) origin pc len os f) (h : UInt8) (atByte : Nat)
    (form : ReleaseSliceFields.Form) (raw : Bytes) (spec : ReleaseSliceFields.Fields)
    (size : raw.length=ReleaseSliceFields.size form) (decoded : ReleaseSliceFields.decode form raw=some spec)
    (wire : ∀ j, (hj : j<raw.length) → octet f ((ports s extra).bytes (atByte+j)) = raw[j]) :
    Option.Rel (holds i refs os) (eval (mountedFields s cs extra h atByte form) f)
      (sliceResult e.program spec os.head? (h.toNat%16) st) := by
  unfold mountedFields
  rw [readFields _ _ _ raw _ _ size wire,decoded,Option.bind_some]
  exact sliceValue i regions e auth input refs os f st old pos ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩ spec
    (fun mode => (ReleaseSliceFields.program_shape form raw spec decoded mode).2)

theorem sliceAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (e : ReleaseHost.Envelope)
    (program : host.program=e.program)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (input : DirectoryMachine.Input (MountedScan.registers s i.admission) (e.program.map UInt8.toFin))
    (h : UInt8) (args : Bytes) (pc len w ifs offset : Nat) (shape : SliceArgs h args)
    (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h args)) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h args st) := by
  obtain ⟨width,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := wire 0 (by simp)
  cases shape with
  | short raw spec family size decoded =>
    rw [show w=4 by omega,shortRoute s cs extra ops h defs call pc refs ifs f family head,
      shortSource host os offset h args st spec family size decoded,program]
    apply fields i regions e auth input refs os f st old pos h _ .short args spec size decoded
    intro j live
    rw [show pc+1+j=pc+(j+1) by omega]
    exact wire (j+1) (by simp;omega)
  | extended k raw form spec family selected size decoded =>
    have four : ReleaseSliceFields.size form=4 := by
      unfold ReleaseSliceFields.policyForm at selected
      split at selected <;> cases selected <;> rfl
    have kind : octet f ((ports s extra).bytes (pc+1))=k := wire 1 (by simp)
    rw [show w=6 by simp only [List.length_cons] at width;omega,
      extendedRoute s cs extra ops h k form defs call pc refs ifs f family selected head kind,
      extendedSource host os offset h k raw st spec family form selected size decoded,program]
    apply fields i regions e auth input refs os f st old pos h _ form raw spec size decoded
    intro j live
    rw [show pc+2+j=pc+(j+2) by omega]
    exact wire (j+2) (by simp;omega)

end RegScript.NanoBase.MountedTrace

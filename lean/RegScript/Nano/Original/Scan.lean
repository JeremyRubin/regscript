import RegScript.Nano.Admission.AdmissionView
import RegScript.Nano.Scan.Evaluation
import RegScript.Nano.Transaction.Witness

namespace RegScript.NanoBase.PresentedScan
open CandidateProbe MountedScan

set_option maxRecDepth 4096
attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity CandidateFrame.size

private def physical (original : Thunk (Option (Frame n))) (read : Fin n → Option Bool) : Frame n := fun j =>
  match read j with
  | some b => b
  | none => match original.get with | some g => g j | none => false

private theorem physical_eq (original : Thunk (Option (Frame n))) (read : Fin n → Option Bool) (g : Frame n)
    (ran : original.get=some g) (valid : ∀ j b, read j=some b → g j=b) : physical original read=g := by
  funext j
  unfold physical
  cases hit : read j with
  | none => simp [ran]
  | some b => exact (valid j b hit).symm

/-- Compute the authenticated scan on demand from the original public
witness. Every unspecified scratch pin still has its scalar value. -/
private def checkedAfter (s : PresentedFrame.Shape) (f : Frame (size s)) (admitted : Option Funded) := do
  let v ← admitted
  let slow := Thunk.mk fun _ => run (prepare s) f
  MountedDirectory.evaluate s v.layout.1.program v.layout.2.1 (physical slow (capturePins s v).read)

def checkedInput (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :=
  checkedAfter (PresentedFrame.shape script stream item control annex) (input script stream item control annex ticks)
    (fundedInput script stream item control annex ticks)

private theorem relNone {P : α → β → Prop} {x : Option α} (h : Option.Rel P x none) : x=none := by cases h;rfl
private theorem relSome {P : α → β → Prop} {x : Option α} {b : β} (h : Option.Rel P x (some b)) :
    ∃ g, x=some g ∧ P g b := by cases h with | some v => exact ⟨_,rfl,v⟩

private theorem after_eq (s : PresentedFrame.Shape) (f : Frame (size s)) (admitted : Option Funded)
    (entry : Option.Rel (FundedRep s) (run (prepare s) f) admitted)
    (parsed : ∀ v, admitted=some v → DirectoryPosition.parse (v.layout.1.program.map UInt8.toFin)=some v.layout.2) :
    checkedAfter s f admitted=run (body s) f := by
  change _=(run (prepare s) f).bind _
  unfold checkedAfter
  cases v_ : admitted with
  | none => rw [v_] at entry;rw [relNone entry];rfl
  | some v =>
    rw [v_] at entry
    obtain ⟨g,ran,rep⟩ := relSome entry
    let slow := Thunk.mk fun _ => run (prepare s) f
    have same := physical_eq slow (livePins s v) g ran (livePins_ok s v g rep)
    change MountedDirectory.evaluate s v.layout.1.program v.layout.2.1 (physical slow (capturePins s v).read)=_
    rw [capturePins_eq,same,ran,Option.bind_some]
    exact MountedDirectory.evaluate_eq s v.layout.1.program v.layout.2.1 v.layout.2.2 g rep.2.2 (parsed v v_)

theorem checkedInput_eq (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    let s := PresentedFrame.shape script stream item control annex
    checkedInput script stream item control annex ticks=run (body s) (input script stream item control annex ticks) :=
  after_eq _ _ _ (prepared_input script stream item control annex ticks) (parseFunded script stream item control annex ticks)

/-- Transport a checked original input to the fixed spent-script port width. -/
def checkedWidth (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (n : Nat) (width : script.length=n) :=
  (checkedInput script stream item control annex ticks).map
    (cast (congrArg (fun w => Frame (size (PresentedFrame.forWidth w stream item control annex))) width))

theorem checkedWidth_eq (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (n : Nat) (width : script.length=n) :
    let p := PresentedFrame.forWidth n stream item control annex
    checkedWidth script stream item control annex ticks n width=run (body p) (fromFrame p
      (PresentedFrame.inputWith n (TransactionFields.scriptBits script n) stream item control annex) ticks) := by
  subst n
  unfold checkedWidth
  rw [checkedInput_eq]
  have wires := TransactionEntry.scriptPins script
  rw [wires]
  let result := run (body (PresentedFrame.shape script stream item control annex)) (input script stream item control annex ticks)
  change result.map id=result
  cases result <;> rfl

end RegScript.NanoBase.PresentedScan

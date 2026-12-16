import RegScript.NanoOriginalAdmission
import RegScript.NanoMountedTerminal
import RegScript.NanoRawReceipt

namespace RegScript.NanoBase.RawSpend
open CandidateProbe PooledEntry PresentedScan OperandFrame

set_option maxRecDepth 8192
attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity CandidateFrame.size

private theorem parseFunded (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (v : Funded)
    (ok : fundedInput script stream item control annex ticks=some v) :
    DirectoryPosition.parse (v.layout.1.program.map UInt8.toFin)=some v.layout.2 := by
  obtain ⟨r,arrived,funded⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨paid,_,rfl⟩ := Option.map_eq_some_iff.mp funded
  change (do let e ← CompiledEnvelope.frame FourHWire.decode script stream item control annex
             let (p,k) ← DirectoryPosition.parse (e.program.map UInt8.toFin)
             pure (e,p,k))=some r at arrived
  simp only [bind,Option.bind_eq_some_iff] at arrived
  obtain ⟨e,_,⟨p,k⟩,found,out⟩ := arrived
  cases Option.some.inj out
  exact found

private def scanDecision (v : Funded) := MountedTerminal.decision (v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin))

/-- Failure and early SUCCESS have terminal receipts. A successfully
scanned ordinary main continues into the raw instruction walker. -/
def terminal (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) : Option Observation :=
  match fundedInput script stream item control annex ticks with
  | none => some CSource.ReleasePublic.zero
  | some v => match scanDecision v with
    | none => some CSource.ReleasePublic.zero
    | some true => some ⟨true,v.paid.remaining,v.paid⟩
    | some false => none

private theorem relNone {x : Option α} {P : α → β → Prop} (h : Option.Rel P x none) : x=none := by cases h;rfl
private theorem relSome {x : Option α} {b : β} {P : α → β → Prop} (h : Option.Rel P x (some b)) :
    ∃ a, x=some a ∧ P a b := by cases h with | some p => exact ⟨_,rfl,p⟩

/-- Every terminal answer is the observation of the closed frame, for
any handlers and any initialization preserving the supplied scan and banks. -/
theorem terminal_eq (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32)
    (extra : Nat) (letShape : PresentedFrame.Shape) (shapeEq : letShape=PresentedFrame.shape script stream item control annex)
    (arms : TapeWalk.Handlers (PresentedExecution.Machine letShape cells extra)) (f : Frame (PresentedExecution.Machine letShape cells extra))
    (scanInput : cast (congrArg (fun p => Frame (PresentedScan.size p)) shapeEq) ((MountedSeed.scan letShape extra).get f)=
      PresentedScan.input script stream item control annex ticks)
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 cells).bank id).slots j
      (MountedSeed.store letShape extra).get f (cell.pin OperandFrame.live)=false)
    (o : Observation) (done_ : terminal script stream item control annex ticks=some o) :
    ((run (PresentedExecution.execute letShape cells extra arms) f).map (observation (PresentedExecution.receipt letShape cells extra))).getD
      CSource.ReleasePublic.zero=o := by
  subst letShape
  let s := PresentedFrame.shape script stream item control annex
  have entry := prepared_input script stream item control annex ticks
  change (MountedSeed.scan s extra).get f=PresentedScan.input script stream item control annex ticks at scanInput
  change Option.Rel (FundedRep s) (run (prepare s) (PresentedScan.input script stream item control annex ticks)) _ at entry
  rw [←scanInput] at entry
  unfold terminal at done_
  cases funded : fundedInput script stream item control annex ticks with
  | none =>
    rw [funded] at entry done_;cases done_
    rw [MountedExecution.rejected s extra arms f (relNone entry)];rfl
  | some v =>
    rw [funded] at entry done_
    obtain ⟨frame,prepared,rep⟩ := relSome entry
    have parsed := parseFunded script stream item control annex ticks v funded
    let a := (retained s).get frame
    have result (terminal_ : scanDecision v≠some false) := MountedTerminal.receipt s extra arms f a v.layout.1.program stream v.layout.2.1 v.layout.2.2
      v.paid frame prepared rfl parsed rep.2.2 rep.1 empty terminal_
    cases ending : scanDecision v with
    | none =>
      simp only [ending,Option.some.injEq] at done_;subst o
      have eq := result (by rw [ending];decide)
      change _=if scanDecision v=some true then _ else _ at eq
      rw [ending,if_neg (by decide : (none : Option Bool)≠some true),PresentedExecution.body,FinalReceipt.close_eq,Layout.get_put] at eq
      exact eq
    | some early =>
      cases early with
      | false => simp [ending] at done_
      | true =>
        simp only [ending,Option.some.injEq] at done_;subst o
        have eq := result (by rw [ending];decide)
        change _=if scanDecision v=some true then _ else _ at eq
        rw [ending,if_pos rfl,PresentedExecution.body,FinalReceipt.close_eq,Layout.get_put] at eq
        exact eq

end RegScript.NanoBase.RawSpend

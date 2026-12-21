import RegScript.Nano.Admission.FundedLayout

namespace RegScript.NanoBase.PresentedScan
open CandidateProbe PresentedAdmission DirectoryMachine

set_option maxRecDepth 8192


private def authenticatedSource (script stream item control : Bytes) (annex : Option Bytes) : Option LayoutResult := do
  let e ← ReleaseHost.authenticate ⟨0,script⟩ ([stream,item,control]++annex.toList)
  let (p,k) ← DirectoryPosition.parse (e.program.map UInt8.toFin)
  pure (e,p,k)

@[csimp] private theorem originalSource : PresentedAdmission.source=authenticatedSource := by
  funext script stream item control annex
  have auth := PresentedFrame.authenticate_eq ⟨0,script⟩ ([stream,item,control]++annex.toList)
  unfold PresentedAdmission.source authenticatedSource
  rw [←PresentedFrame.frame_eq]
  have eq : PresentedFrame.frame script stream item control annex=ReleaseHost.authenticate ⟨0,script⟩ ([stream,item,control]++annex.toList) := by
    cases annex <;> exact auth
  rw [eq]

/-- Result supplied by a successfully funded original witness. -/
structure Funded where
  layout : LayoutResult
  paid : PooledEntry.Receipt

def fund (s : PresentedFrame.Shape) (control : Bytes) (annex : Option Bytes) (ticks : UInt32) (r : LayoutResult) :=
  (EntryProgram.unpack (debit s control annex r.1.program.length ticks r.2.2)).map (Funded.mk r)

def fundedInput (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) : Option Funded :=
  (source script stream item control annex).bind (fund (PresentedFrame.shape script stream item control annex) control annex ticks)

theorem parseFunded (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (v : Funded)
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

private theorem thenRel {P : α → β → Prop} {Q : γ → δ → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel P a b) (left : α → Option γ) (right : β → Option δ)
    (step : ∀ x y, P x y → Option.Rel Q (left x) (right y)) : Option.Rel Q (a.bind left) (b.bind right) := by
  cases h with | none => exact .none | some h => exact step _ _ h

def FundedRep (s : PresentedFrame.Shape) (entry : Frame (size s)) (v : Funded) : Prop :=
  let a := (retained s).get entry
  let r := v.layout
  EntryProgram.unpack (bits ((PresentedAdmission.receipt s).get a))=some v.paid ∧
    PresentedFrame.observe s ((PresentedAdmission.authenticated s).get a)=some r.1 ∧
    Reports (r.1.program.map UInt8.toFin) r.2.1.header (MountedScan.registers s a) r.2

/-- The physical receipt sign bit gates the scanner using exactly the
funded directory and original program recovered from the presentation. -/
theorem prepared_input (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    let s := PresentedFrame.shape script stream item control annex
    Option.Rel (FundedRep s) (run (prepare s) (input script stream item control annex ticks))
      (fundedInput script stream item control annex ticks) := by
  let s := PresentedFrame.shape script stream item control annex
  let f : Frame (size s) := input script stream item control annex ticks
  let l := retained s
  change Option.Rel (FundedRep s) (run (prepare s) f) _
  rw [prepare_eq s f]
  have in_ : l.get f=PresentedAdmission.input script stream item control annex ticks := Layout.get_put ..
  change Option.Rel _ ((run _ (l.get f)).bind _) _
  rw [in_]
  apply thenRel (source_layout script stream item control annex ticks)
  intro a r data
  let raw := bits ((PresentedAdmission.receipt s).get a)
  have value : a ((PresentedAdmission.receipt s).pin 64)=raw.getLsbD 64 := (bits_at ((PresentedAdmission.receipt s).get a) (⟨64,by decide⟩ : Fin 65)).symm
  change Option.Rel _ (if a _ then some (l.put f a) else none) (fund s control annex ticks r)
  rw [value]
  unfold fund
  rw [←data.1]
  cases flag : raw.getLsbD 64 with
  | false =>
    have bad : EntryProgram.unpack raw=none := by unfold EntryProgram.unpack;rw [flag];rfl
    rw [show EntryProgram.unpack (bits ((PresentedAdmission.receipt s).get a))=none from bad];exact .none
  | true =>
    let paid := PooledEntry.Receipt.mk ⟨raw.extractLsb' 32 32⟩ ⟨raw.extractLsb' 0 32⟩ 0 0 0
    have ok : EntryProgram.unpack raw=some paid := by unfold EntryProgram.unpack;rw [flag];rfl
    rw [show EntryProgram.unpack (bits ((PresentedAdmission.receipt s).get a))=some paid from ok]
    apply Option.Rel.some
    change EntryProgram.unpack (bits ((PresentedAdmission.receipt s).get (l.get (l.put f a))))=some paid ∧ _
    simpa only [l,FundedRep,Layout.get_put] using (show EntryProgram.unpack raw=some paid ∧ _ from ⟨ok,data.2⟩)

end RegScript.NanoBase.PresentedScan

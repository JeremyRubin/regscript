import RegScript.Nano.Original.Receipt
import RegScript.Nano.Raw.Evaluation
import RegScript.Nano.Admission.Auth
import RegScript.BaseModeProof

namespace RegScript.NanoBase.RawSpend
open PresentedScan PooledEntry

private theorem wrongWidth (script stream item control : Bytes) (ann : Option Bytes) (ticks : UInt32)
    (bad : script.length≠34) : fundedInput script stream item control ann ticks=none := by
  have miss (program : Bytes) : CompiledMerkle.committed program (control.drop 1) script=false := by
    apply Bool.eq_false_iff.mpr
    intro same
    apply bad
    have scriptEq := eq_of_beq (show (script==_)=true from same)
    rw [scriptEq,List.length_append,Auth.root_width _ _ (show (Host.tagged Hash.sha256 "TapLeaf" (0xda::Host.varBytes program)).length=32 from Hash.sha256_length _)]
    rfl
  have reject (dec : Option Bytes) : Candidate.spec item (control.drop 1) script dec=none := by
    cases dec <;> simp only [Candidate.spec,miss,Bool.false_eq_true,if_false,bind,guard,failure,Option.bind_none,Option.bind_some]
  unfold fundedInput PresentedAdmission.source
  rw [CompiledEnvelope.frame_eq]
  simp only [bind,reject,Option.bind_none,Option.bind_fun_none]

private theorem originalEq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (t : UInt32) (atoms : ∀ i,tx.inputs[idx.toNat]?=some i →
      ∀ v,fundedInput i.spent.script stream item control annex t=some v →
        InstructionAgreement tx idx i (PresentedFrame.forWidth 34 stream item control annex) stream v) :
    spend tx idx stream item control annex t=BaseMode.verify tx idx ([stream,item,control]++annex.toList) t := by
  cases picked : tx.inputs[idx.toNat]? with
  | none =>
    unfold spend BaseMode.verify BaseMode.verifyUsing BaseMode.verifyComparing ReleaseHost.presentedUsing
    rw [presented_eq];simp only [picked,Option.bind_none,bind,Option.getD_none]
  | some i =>
    rw [baseFromFunding tx idx i picked]
    by_cases width : i.spent.script.length=34
    · cases funded : fundedInput i.spent.script stream item control annex t with
      | none =>
        apply spend_of_terminal tx idx stream item control annex t i picked width
        unfold terminal;rw [funded];rfl
      | some v =>
        obtain ⟨pre,entry,same⟩ := funded_receipt tx idx stream item control annex t i picked width v funded (atoms i picked v funded)
        rw [spend_program]
        apply same.trans
        simp only [Option.bind_some,sourceRun,entry,bind,pure]
        cases ReleaseInterpreter.run (hostFor tx idx i v.layout.1) v.layout.1.program stream pre.remaining.toNat <;> rfl
    · rw [wrongWidth i.spent.script stream item control annex t width]
      unfold spend;rw [presented_eq];simp [picked,guard,width,bind,failure]

/-- A terminal scan settles the public result for every original input,
including malformed directories and early SUCCESS. No opcode-step
agreement is required. -/
theorem terminal_receipt_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (ann : Option Bytes)
    (ticks : UInt32) (i : Host.Input) (selected : tx.inputs[idx.toNat]?=some i) (width : i.spent.script.length=34)
    (o : Observation) (answer : terminal i.spent.script stream item control ann ticks=some o) :
    spend tx idx stream item control ann ticks=o ∧ BaseMode.verify tx idx ([stream,item,control]++ann.toList) ticks=o := by
  have scalar := spend_of_terminal tx idx stream item control ann ticks i selected width o answer
  refine ⟨scalar,Eq.trans (Eq.symm (originalEq tx idx stream item control ann ticks ?_)) scalar⟩
  intro picked found v paid
  have same := Option.some.inj (found.symm.trans selected)
  subst picked
  intro ad sameLength defs authenticated reported parsed scanned
  have ordinary : MountedTerminal.decision (v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin))=some false := by
    unfold MountedTerminal.decision
    rw [parsed,Option.bind_some,scanned]
  unfold terminal at answer
  rw [paid] at answer
  change (match MountedTerminal.decision _ with
    | none => some CSource.ReleasePublic.zero
    | some true => some ⟨true,v.paid.remaining,v.paid⟩
    | some false => none)=some o at answer
  rw [ordinary] at answer
  contradiction

/-- Dispatch must agree on the funded program selected by this witness. -/
def DispatchAgreement (tx : Host.Tx) (idx : UInt32) (w : List Bytes) (ticks : UInt32) : Prop :=
  let forInput (stream item control : Bytes) (ann : Option Bytes) :=
    ∀ i,tx.inputs[idx.toNat]?=some i → ∀ v,fundedInput i.spent.script stream item control ann ticks=some v →
      InstructionAgreement tx idx i (PresentedFrame.forWidth 34 stream item control ann) stream v
  match w with
  | [s,p,c] => forInput s p c none
  | [s,p,c,a] => forInput s p c (some a)
  | _ => True

private theorem wrongItems (tx : Host.Tx) (idx : UInt32) (w : List Bytes) (t : UInt32) (bad : w.length≠3 ∧ w.length≠4) :
    BaseMode.verify tx idx w t=CSource.ReleasePublic.zero := by
  unfold BaseMode.verify BaseMode.verifyUsing BaseMode.verifyComparing ReleaseHost.presentedUsing
  cases chosen : tx.inputs[idx.toNat]? with
  | none => rfl
  | some i =>
    have rejected : ReleaseHost.authenticate i.spent w=none := by
      change ReleaseHost.authenticateUsing Hash.sha256 FourHWire.decode i.spent w=none
      rw [←CompiledEnvelope.authenticate_eq]
      unfold CompiledEnvelope.authenticate
      generalize reverse : w.reverse=ws
      have length := congrArg List.length reverse
      simp only [List.length_reverse] at length
      rcases ws with _ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,xs⟩⟩⟩⟩⟩ <;> simp_all
    change ((ReleaseHost.authenticate i.spent w).bind _).getD _=_
    rw [rejected];rfl

theorem verify_eq_of_instructions (tx : Host.Tx) (idx : UInt32) (w : List Bytes) (ticks : UInt32)
    (atoms : DispatchAgreement tx idx w ticks) : verify tx idx w ticks=BaseMode.verify tx idx w ticks := by
  rcases w with _ | ⟨s,_ | ⟨p,_ | ⟨c,_ | ⟨a,_ | ⟨b,bs⟩⟩⟩⟩⟩
  · exact (wrongItems tx idx [] ticks (by decide)).symm
  · exact (wrongItems tx idx [s] ticks (by simp)).symm
  · exact (wrongItems tx idx [s,p] ticks (by simp)).symm
  · exact originalEq tx idx s p c none ticks atoms
  · exact originalEq tx idx s p c (some a) ticks atoms
  · exact (wrongItems tx idx (s::p::c::a::b::bs) ticks (by simp)).symm

theorem cSource_eq_of_instructions (env : CSource.ReleaseVerifier.Environment) (available : env.workspace.available)
    (memory : FourHNative.Memory) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32)
    (atoms : DispatchAgreement tx idx witness ticks) :
    ReleaseHost.presented (ReleaseHost.nativeDecoder memory)
      (fun h w n => CSource.ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness=verify tx idx witness ticks := by
  rw [verify_eq_of_instructions tx idx witness ticks atoms]
  exact BaseMode.verify_eq env available memory tx idx witness ticks

end RegScript.NanoBase.RawSpend

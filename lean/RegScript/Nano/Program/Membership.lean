import RegScript.Nano.Program.PolicyMembership
import RegScript.Nano.Program.CoreMembership

namespace RegScript.NanoBase.RawSpend
open ReleaseControl PresentedScan ScannedOperands

/-- The scanner's paths in the main program and every admitted routine
suffice to discharge the mounted walker's instruction premise. -/
theorem dataOfCore (v : Funded) (core : ∀ h args,Core h args → DataAtom (.ordinary h args)) : DataProgram v := by
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  constructor
  · intro code parsed pc op os path
    have membership := scanned d false d.main code parsed pc op os path
    cases membership with
    | effect h k args kind shape => exact .inl (effectMembership h k args kind shape)
    | core h args form => exact .inl (core h args form)
    | policy h k args g form allowed _ =>
      exact .inl (policyMembership h k args g form allowed.1)
    | call id _ _ => exact .inr (.inl ⟨id,rfl⟩)
    | batch b _ _ _ _ => exact .inr (.inr ⟨b,rfl⟩)
    | bank dst kind id age _ _ _ _ => exact .inl (.bank dst kind id age)
  · intro wire _ rt parsed pc op os path
    have membership := ScannedOperands.routine d wire rt parsed pc op os path
    cases membership with
    | effect h k args kind shape => exact effectMembership h k args kind shape
    | core h args form => exact core h args form
    | policy h k args g form allowed _ =>
      exact policyMembership h k args g form allowed.1
    | call _ mode _ => contradiction
    | batch _ mode _ _ _ => contradiction
    | bank dst kind id age _ _ _ _ => exact .bank dst kind id age

theorem dispatchOfData (tx : Host.Tx) (idx : UInt32) (w : List Bytes) (ticks : UInt32)
    (funded : ∀ v,DataProgram v) : DispatchAgreement tx idx w ticks := by
  have go (stream item control : Bytes) (annex : Option Bytes) (input : Host.Input) (chosen : tx.inputs[idx.toNat]?=some input)
      (v : Funded) (got : fundedInput input.spent.script stream item control annex ticks=some v) :
      InstructionAgreement tx idx input (PresentedFrame.forWidth 34 stream item control annex) stream v :=
    data_instructions tx idx input chosen _ stream v (parseFunded _ _ _ _ _ _ v got) (fundedStream _ _ _ _ _ _ v got) (funded v)
  rcases w with _|⟨s,_|⟨p,_|⟨c,_|⟨a,_|⟨b,bs⟩⟩⟩⟩⟩
  · trivial
  · trivial
  · trivial
  · exact go s p c none
  · exact go s p c (some a)
  · trivial

end RegScript.NanoBase.RawSpend

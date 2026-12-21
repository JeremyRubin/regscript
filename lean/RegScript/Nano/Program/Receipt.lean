import RegScript.Nano.Program.Membership

namespace RegScript.NanoBase.RawSpend
open PresentedScan

/-- Every instruction reachable in a funded main or routine has a
verified physical transition on the shared frame. -/
theorem fundedProgram (v : Funded) : DataProgram v := by
  apply dataOfCore v
  intro h args form
  exact coreMembership h args form

/-- All seven public receipt fields agree for every transaction, input
index, witness item list, and initial budget. -/
theorem verify_eq (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    verify tx idx witness ticks=BaseMode.verify tx idx witness ticks :=
  verify_eq_of_instructions tx idx witness ticks (dispatchOfData tx idx witness ticks fundedProgram)

/-- Run the closed bit program for this public frame shape on the
ordinary transaction fields and witness. The optional annex is one
more input item in the Base verifier. -/
theorem program_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    let t := TransactionFields.shape tx
    let s := PresentedFrame.forWidth 34 stream item control annex
    FinalReceipt.observe (run (program t s) ((FinalReceipt.input _).put (fun _ => false)
      (input tx idx stream item control annex ticks (WalkTransaction.width+WalkCurve.width))))=
      BaseMode.verify tx idx ([stream,item,control]++annex.toList) ticks := by
  dsimp only
  rw [←spend_program]
  cases annex with
  | none => exact verify_eq tx idx [stream,item,control] ticks
  | some a => exact verify_eq tx idx [stream,item,control,a] ticks

/-- The source-linked C entry and the raw NanoBase frame return the
same receipt under the resident C workspace and finalizer contract. -/
theorem cSource_eq (env : CSource.ReleaseVerifier.Environment) (available : env.workspace.available)
    (memory : FourHNative.Memory) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    ReleaseHost.presented (ReleaseHost.nativeDecoder memory)
      (fun h w n => CSource.ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness=verify tx idx witness ticks := by
  rw [verify_eq]
  exact BaseMode.verify_eq env available memory tx idx witness ticks

end RegScript.NanoBase.RawSpend

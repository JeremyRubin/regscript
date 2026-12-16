import RegScript.NanoProgramMembership

namespace RegScript.NanoBase.RawSpend
open PresentedScan

/-- Run the closed bit program for this public frame shape on the
ordinary transaction fields and witness. The optional annex is one
more input item in the Base verifier. -/
theorem program_eq_of_data (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32)
    (i : Host.Input) (chosen : tx.inputs[idx.toNat]?=some i)
    (covered : ∀ v,fundedInput i.spent.script stream item control annex ticks=some v → DataProgram v) :
    let t := TransactionFields.shape tx
    let s := PresentedFrame.forWidth 34 stream item control annex
    FinalReceipt.observe (run (program t s) ((FinalReceipt.input _).put (fun _ => false)
      (input tx idx stream item control annex ticks (WalkTransaction.width+WalkCurve.width))))=
      BaseMode.verify tx idx ([stream,item,control]++annex.toList) ticks := by
  dsimp only
  rw [←spend_program]
  exact data_receipt_eq tx idx i chosen stream item control annex ticks covered

end RegScript.NanoBase.RawSpend

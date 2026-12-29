import RegScript.Nano.CPU.Transition
import RegScript.Nano.Program.Receipt

namespace RegScript.NanoBase.CPU
open RawSpend

/-- The caller chooses the clocked backend before symbolic execution.
Only the public frame shapes determine the ROM and its cycle count. -/
def processor (t : TransactionFields.Shape) (p : PresentedFrame.Shape) :=
  compile (program t p)

theorem receipt_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes)
    (annex : Option Bytes) (ticks : UInt32) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    let frame := (FinalReceipt.input _).put (fun _ => false)
      (input tx idx stream item control annex ticks (WalkTransaction.width + WalkCurve.width))
    FinalReceipt.observe ((processor t p).execute ⟨0, some frame⟩).data =
      BaseMode.verify tx idx ([stream,item,control] ++ annex.toList) ticks := by
  dsimp only [processor]
  rw [compile_eq]
  exact program_eq tx idx stream item control annex ticks

end RegScript.NanoBase.CPU

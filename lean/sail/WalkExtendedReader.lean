import WalkExtendedDispatch
import WalkExtendedTx
import WalkExtendedVector
import WalkExtendedStreamCode

/-! Both packed selectors and direct extensions share the same reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

structure Reader (text : List Nat) (start ext byte take : Nat) : Prop extends
    Shared text start ext byte take where
  route : Route (loadLinked text 0) ext
  simple : Simple (loadLinked text 0) ext byte
  stream : Stream (loadLinked text 0) ext byte

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    {op : Extensions.Opcode} (found : Extensions.opcode b bs = some op) :
    ReleaseRange.physical Extensions.reader dir current depth b bs =
      op.frame (b.toNat%16) bs := by
  rw [ReleaseRange.physical, Extensions.reader, found]
  dsimp only
  cases op.frame (b.toNat%16) bs <;> rfl

theorem lo_eq (b : UInt8) : lo b = b.toNat%16 :=
  (show ∀ i : Fin 256, lo (UInt8.ofFin i) = (UInt8.ofFin i).toNat%16
    by decide +kernel) b.toFin

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended

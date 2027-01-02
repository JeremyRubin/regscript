import RegScript.RV.Verifier.Indexed
import ExecSliceDecodeCode
import VerifierLeaf

/-! Check all operand decoders in the linked packed slice. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_decode_code : SliceOp.DecodeCode code 4153 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl


run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

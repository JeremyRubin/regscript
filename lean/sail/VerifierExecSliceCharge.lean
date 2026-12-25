import Verifier
import ExecSliceChargeCode

/-! Match the width, ordinal and receipt paths of rs_packed_slice. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_charge_code : SliceOp.ChargeCode code 4964 := by
  constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

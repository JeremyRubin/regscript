import VerifierFetch
import ZstdFseWidthCode

/-! Bind the frequency width calculation and both exits to read_fse. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_fse_width : Fse.WidthCode code 10991 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

import VerifierFetch
import Zstd.Build.RowCode

/-! Bind the table row loop and the return to build_fse. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_build_row : Build.RowCode code 9204 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

import VerifierFetch
import Zstd.Build.ScatterCode

/-! Bind both scatter loops to the linked build_fse instructions. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_build_scatter : Build.ScatterCode code 9204 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

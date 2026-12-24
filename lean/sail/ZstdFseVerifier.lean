import VerifierFetch
import ZstdFseCode

/-! Check the entry, log validation and rejection of the linked FSE reader. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_read_fse : Fse.Code code 10992 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

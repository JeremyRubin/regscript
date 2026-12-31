import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdFseCode

/-! Check the entry, log validation and rejection of the linked FSE reader. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_read_fse : Fse.Code code ZstdPC.readFse := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

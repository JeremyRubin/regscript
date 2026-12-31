import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdFseWidthCode

/-! Bind the frequency width calculation and both exits to read_fse. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_fse_width : Fse.WidthCode code ZstdPC.readFse := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

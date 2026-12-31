import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdFseValueCode

/-! Bind extraction, the short-input exits and the optional bit to read_fse. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_fse_value : Fse.ValueCode code ZstdPC.readFse := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

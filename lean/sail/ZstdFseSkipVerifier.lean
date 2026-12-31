import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdFseSkipCode

/-! The skip loop and all four exits in the linked read_fse. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_fse_skip : Fse.SkipCode code ZstdPC.readFse := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

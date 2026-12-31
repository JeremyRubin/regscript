import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdFseInitCode

/-! Bind the prologue and its direct call to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_fse_init : Fse.InitCode code ZstdPC.readFse := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

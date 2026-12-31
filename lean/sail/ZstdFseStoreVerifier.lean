import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdFseStoreCode

/-! Check the frequency store, loop exits and builder transfer against
    the linked read_fse instructions. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_fse_store : Fse.StoreCode code ZstdPC.readFse ZstdPC.buildFse := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

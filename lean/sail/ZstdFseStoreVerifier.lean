import VerifierFetch
import ZstdFseStoreCode

/-! Check the frequency store, loop exits and builder transfer against
    the linked read_fse instructions. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_fse_store : Fse.StoreCode code 9011 9204 := by
  constructor
  all_goals first | (intro op w; rfl) | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

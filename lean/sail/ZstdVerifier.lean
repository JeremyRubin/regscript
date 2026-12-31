import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdEntry

/-! Check the compact Zstd direct entry against the linked release bytes. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem zstd_entry : ZstdOp.EntryCode code ZstdPC.raw ZstdPC.decode := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

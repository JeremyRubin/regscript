import Zstd.Paged.LocalCode
import Zstd.Sequence.AdvanceVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_local_advance : LocalCode code 8769 :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

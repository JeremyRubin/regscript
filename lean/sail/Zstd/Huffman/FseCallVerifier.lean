import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Huffman.FseCallCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_weight_fse_call : Block.WeightFseCode code ZstdPC.block ZstdPC.readFse := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

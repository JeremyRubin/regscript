import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Sequence.CopyMatchCode

namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem dispatch : DispatchCode (loadLinked text 0) ZstdPC.block := by
  change DispatchCode code ZstdPC.block
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

theorem pair : PairCode (loadLinked text 0) ZstdPC.block := by
  change PairCode code ZstdPC.block
  constructor
  · intro lane op w; cases lane <;> rw [Indexed.replay_eq] <;> rfl
  · intro lane; cases lane <;> rw [Indexed.direct_eq] <;> rfl
  · intro lane op w; cases lane <;> rw [Indexed.replay_eq] <;> rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl

theorem grow : GrowCode (loadLinked text 0) ZstdPC.block := by
  change GrowCode code ZstdPC.block
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

theorem finish : FinishCode (loadLinked text 0) ZstdPC.block := by
  change FinishCode code ZstdPC.block
  intro op w
  rw [Indexed.replay_eq]
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

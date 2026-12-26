import VerifierFetch
import Zstd.Sequence.CopyMatchCode

namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem dispatch : DispatchCode (loadLinked text 0) 6833 := by
  constructor <;> intro op w <;> rfl

theorem pair : PairCode (loadLinked text 0) 6833 := by
  constructor
  · intro lane op w; cases lane <;> rfl
  · intro lane; cases lane <;> rfl
  · intro lane op w; cases lane <;> rfl
  · intro op w; rfl
  · rfl

theorem grow : GrowCode (loadLinked text 0) 6833 := by
  constructor <;> first | rfl | intro op w; rfl

theorem finish : FinishCode (loadLinked text 0) 6833 := by
  intro op w
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

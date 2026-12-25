import WalkExecAllBaseBodies
import WalkExecAllBaseCallsLinked
import WalkExecAllBaseTailLinked

/-! Use the release switch and all of its linked branch targets together. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def releaseBaseSites : BaseSites :=
  { base := 5192, byte := 3216, hash := 7722, slice := 4964,
    operand := 4423, segments := 4722, source := 4268 }

theorem releaseBaseLinks : BaseLinks text rodata dataAddress walkStart releaseBaseSites :=
  ⟨exec_base_reads, baseTails, baseCalls⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

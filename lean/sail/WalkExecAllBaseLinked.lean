import VerifierExecBaseByte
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
  { base := 3851, byte := 2234, hash := 5908, slice := 3623,
    operand := 3450, segments := 3462, source := 3281 }

theorem releaseBaseLinks : BaseLinks text rodata dataAddress walkStart releaseBaseSites :=
  ⟨exec_base_reads, baseTails, baseCalls⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

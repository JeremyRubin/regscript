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
  { base := 4089, byte := 2472, hash := 6182, slice := 3861,
    operand := 3688, segments := 3700, source := 3519 }

theorem releaseBaseLinks : BaseLinks text rodata dataAddress walkStart releaseBaseSites :=
  ⟨exec_base_reads, baseTails, baseCalls⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

import WalkExecStackBounds
import WalkExecEffectMemory
import WalkExecCallHeader

/-! A reader step leaves the stream and caller table intact. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {m a : RAM} {pc length pos : Nat}

def ReadStep (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-writerDepth ∨ v 2 ≤ k) → (k < v 2+10104 ∨ v 2+10112 ≤ k) →
    (k < v 10+16 ∨ v 10+28 ≤ k) → a k = m k

theorem ReadStep.stream (same : ReadStep v a m) (entry : DequeCaller domain v caller pc)
    (counters : StreamCounters v m length pos) : StreamCounters v a length pos := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact counters.keep (fun k lo hi => same k (by omega) (by omega) (by omega))

theorem ReadStep.table (same : ReadStep v a m) (entry : DequeCaller domain v caller pc) :
    TableIntact v a m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun k h => same k (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

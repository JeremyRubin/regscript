import WalkExecRangeWrites
import WalkExecFree

/-! A failed range may leave partial charges or a changed ordinal.
  Keep its write footprint when unwinding directly to cleanup. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v caller : Registers}
  {pc site owner : Nat} {m a : RAM}

theorem VisitWrites.range (same : VisitWrites v a m) : RangeWrites v a m :=
  fun k sp frames _ _ => same k (by omega) (by omega)

def FailedRange (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) :=
  ∃ a, RangeWrites v a m ∧ ThroughFree text domain s v caller pc a site owner false

theorem FailedRange.prepend (prefixWrites : RangeWrites v a m)
    (failure : FailedRange text domain s v caller pc a site owner) :
    FailedRange text domain s v caller pc m site owner := by
  obtain ⟨z, writes, done⟩ := failure
  exact ⟨z, writes.trans prefixWrites, done⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

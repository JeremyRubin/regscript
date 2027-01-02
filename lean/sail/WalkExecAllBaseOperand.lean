import WalkExecAllBaseMemory
import WalkExecAllBaseSource

/-! A resolved source remains live while disjoint descriptors are filled. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {t : Registers} {a m : RAM} {offset ptr : Nat} {xs : Bytes}

structure BaseSpan (e : Main) (t : Registers) (m : RAM) (offset ptr : Nat) (xs : Bytes) : Prop where
  pointer : readLE m 8 (BaseOp.base t+offset) = ptr
  size : readLE m 8 (BaseOp.base t+offset+8) = xs.length
  borrow : SourceOp.Borrow e.domain m ptr xs
  stack : ptr+xs.length ≤ BaseOp.base t ∨ t 2 ≤ ptr
  reader : ptr+xs.length ≤ t 11 ∨ t 11+24 ≤ ptr
  small : xs.length ≤ 520

theorem BaseSpan.keep (span : BaseSpan e t m offset ptr xs)
    (same : ∀ i, BaseOp.base t+offset ≤ i → i < BaseOp.base t+offset+16 → a i = m i)
    (outside : ∀ i, (i < BaseOp.base t ∨ t 2 ≤ i) →
      (i < t 11+16 ∨ t 11+24 ≤ i) → a i = m i) :
    BaseSpan e t a offset ptr xs := by
  have := span.stack
  have := span.reader
  refine ⟨?_, ?_, span.borrow.keep (fun i lo hi => outside i (by omega) (by omega)),
    span.stack, span.reader, span.small⟩
  · refine (read_same _ _ ?_).trans span.pointer
    exact fun i lo hi => same i lo (by omega)
  refine (read_same _ _ ?_).trans span.size
  exact fun i lo hi => same i (by omega) (by omega)


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

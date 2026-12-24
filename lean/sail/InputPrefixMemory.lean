import InputWorkspace
import RegScript.RV.Verifier.PooledEntry

/-! The pooled entry saves three words in the caller frame, clears two
  receipts and resets the workspace error. All other bytes survive the
  transition from the public entry to the first witness descriptor. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

def OutsideOutput (r : Registers) (p n : Nat) : Prop :=
  r 16 = 0 ∨ r 16+20 ≤ p ∨ p+n ≤ r 16

private theorem clearAway (m : RAM) (p k : Nat)
    (away : p = 0 ∨ k < p ∨ p+20 ≤ k) : clearReceipt m p k = m k := by
  unfold clearReceipt
  split
  · rfl
  iterate 5 rw [store_outside _ _ _ _ _ (by omega)]

theorem initialized_keep (r : Registers) (m : RAM) (k : Nat)
    (stack : k < frame r ∨ frame r+48 ≤ k)
    (out : r 16 = 0 ∨ k < r 16 ∨ r 16+20 ≤ k)
    (err : k < r 10+4048 ∨ r 10+4052 ≤ k) : initialized m r k = m k := by
  have localReceipt : clearReceipt (start m r) (frame r+4) k = m k := by
    rw [clearAway _ _ _ (by omega), start, clearAway _ _ _ out]
    apply Spill.untouched_byte
    intro x mem
    have inside : ∀ y ∈ Verifier.Pooled.saved, y.2+8 ≤ 48 := by decide
    have := inside x mem
    omega
  change resetWorkspace (clearReceipt (start m r) (frame r+4)) (r 10) k = _
  unfold resetWorkspace
  split
  · exact localReceipt
  rw [store_outside _ _ _ _ _ (by omega), localReceipt]

theorem initialized_read (r : Registers) (m : RAM) (p n : Nat)
    (stack : p+n ≤ frame r ∨ frame r+48 ≤ p) (out : OutsideOutput r p n)
    (err : p+n ≤ r 10+4048 ∨ r 10+4052 ≤ p) :
    readLE (initialized m r) n p = readLE m n p := by
  unfold OutsideOutput at out
  exact read_same _ _ fun k lo hi => initialized_keep r m k (by omega) (by omega) (by omega)

theorem initialized_error {r : Registers} (m : RAM) (live : r 10 ≠ 0) :
    readLE (initialized m r) 4 (r 10+4048) = 0 := by
  change readLE (resetWorkspace (clearReceipt (start m r) (frame r+4)) (r 10)) 4 _ = _
  rw [resetWorkspace, if_neg live]
  exact read_store _ _ _ _ (by decide)

theorem initialized_ok {r : Registers} (m : RAM) (live : r 10 ≠ 0) :
    workspaceOK (initialized m r) (r 10) = true := by
  rw [workspaceOK, initialized_error m live]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

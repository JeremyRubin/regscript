import WalkExecBankRows
import WalkExecBankView

/-! Turn the scanned descriptors into the bank view at execution
  entry. Only the original descriptors and length-table field must
  survive allocation. Cursor and arena pointers are installed later. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v t caller : Registers} {m a : RAM}
  {pc id storage size used lengths out workspace slots width cost : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseDirectory.Bank}
  {bank : ReleaseMachine.Bank} {dir : ReleaseControl.Directory} {program : List UInt8}

open SourceOp ReleaseInterpreter

theorem BankStorage.initial (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (table : ∀ k, v 2+8184 ≤ k → k < v 2+9752 → a k = m k)
    (pool : readLE a 8 (v 10+352) = poolBase v)
    (arena : readLE a 8 (v 2+9768) = storage)
    (outside : OutsideDeque v storage (storageBytes dir))
    (room : storage+storageBytes dir ≤ 2^64)
    (clear : arrayFlag dir = true → Cleared domain a storage (storageBytes dir) ∧
      (storage+storageBytes dir ≤ v 2-writerDepth ∨ v 2+22576 ≤ storage)) :
    BankView domain v a (readLE m 8 (v 2+9744)) storage (initialBanks dir.banks) := by
  intro z t writes machine scratch
  have := entry.fits 2
  have := entry.top
  have := outside.2
  have := entry.machine
  have := entry.low
  have := entry.high
  have keep (k : Nat) (lo : v 2+8184 ≤ k) (hi : k < v 2+9752) : z k = m k :=
    (writes k (by omega) (by omega) (by omega) (by omega)).trans (table k lo hi)
  have rows := data.rows.keep (a := z) (fun k lo hi => keep k lo (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [machine]
    exact (read_same _ _ (fun k lo hi => writes k (by omega) (by omega)
      (by omega) (by omega))).trans pool
  · unfold poolBase; omega
  · intro k lo hi
    unfold poolBase at lo hi
    exact entry.stack k (by omega) (by omega)
  · rw [initialCount]
    exact (read_same 4 (v 2+9724) (fun k lo hi => keep k (by omega) (by omega))).trans data.count
  · rw [initialCount]
    exact rows.limit
  · exact read_same 8 (v 2+9744) (fun k lo hi => keep k (by omega) hi)
  · exact (read_same 8 (v 2+9768) (fun k lo hi => writes k (by omega) (by omega)
      (by omega) (by omega))).trans arena
  intro id bank found
  rw [machine]
  refine rows.fresh entry (ReleaseDirectory.parse_plan parsed) room outside.2 ?_ found
  intro array
  have declared : dir.banks ≠ [] := by
    intro nil
    rw [nil] at array
    contradiction
  have tableZero := data.lengths
  rw [if_neg declared] at tableZero
  have flag : arrayFlag dir = true := by
    simpa [arrayFlag, residentBanks, declared] using array
  obtain ⟨⟨fits, mapped, zero⟩, stack⟩ := clear flag
  refine ⟨tableZero, ⟨fits, mapped, ?_⟩, ?_⟩
  · intro k lo hi
    change k < storage+storageBytes dir at hi
    exact (writes k (by omega) (by omega) (by omega) (by omega)).trans (zero k lo hi)
  change t 12+16 ≤ storage ∨ storage+storageBytes dir ≤ t 12
  omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

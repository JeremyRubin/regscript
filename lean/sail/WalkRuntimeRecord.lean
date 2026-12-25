import WalkExplicitCommit
import WalkRuntimeBanks

/-! Interpret the physical six-word record as the release bank
  including the high array bit in its logical width word. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}
variable {p k size : Nat} {dir : ReleaseControl.Directory}
open ReleaseDirectory (Bank)

theorem storedBank.shape (valid : validWord (raw%4096)) :
    let b := storedBank used raw cap
    b.array = decide (2048 ≤ raw%4096) ∧ b.width = widthOf (raw%4096) ∧
    b.count = if 2048 ≤ raw%4096 then cap else 0 := by
  have := valid.width
  by_cases array : 2048 ≤ raw%4096 <;>
    simp [Bank.count, Bank.width, Bank.array, storedBank, Nat.testBit_eq_decide_div_mod_eq,
      array] <;> omega

theorem bankRecord.cells (allowed : bankAllowed used raw cap) :
    BankCells v (bankRecord v m i used cap (raw%4096)) i (storedBank used raw cap) := by
  obtain ⟨_, ok, fits⟩ := allowed
  have := capBound ok fits
  have := ok.width
  have := ok.stride
  obtain ⟨_, width, count⟩ := storedBank.shape (used := used) (cap := cap) ok
  constructor
  · unfold bankRecord bankSlot bankAddress
    iterate 5 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show used < 2^32 by omega)
  · unfold bankRecord bankSlot bankAddress
    iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show cap < 2^32 by omega)
  · unfold bankRecord bankSlot bankAddress
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · rw [count]
    unfold bankRecord bankSlot bankAddress
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by change (if 2048 ≤ raw%4096 then cap else 0) < 2^32; split <;> omega)
  · rw [width]
    unfold bankRecord bankSlot bankAddress
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show widthOf (raw%4096) < 2^32 by omega)
  exact read_store _ _ _ _ (show strideOf (raw%4096) < 2^32 by omega)

theorem bankRecord.keep (k : Nat) (away : k < bankAddress v i ∨ bankAddress v i+24 ≤ k) :
    bankRecord v m i used cap base k = m k := by
  unfold bankAddress at away
  unfold bankRecord bankSlot
  iterate 6 rw [store_outside _ _ _ _ _ (by omega)]

theorem committedRAM.cells (small : i < 64) (allowed : bankAllowed used raw cap) :
    BankCells v (committedRAM v m i used cap (raw%4096)) i (storedBank used raw cap) := by
  apply (bankRecord.cells (m := m) allowed).keep
  intro k lo hi
  unfold bankAddress at lo hi
  rw [committedRAM, offsetRAM, store_outside _ _ _ _ _ (by omega)]
  unfold placedRAM
  split
  · exact store_outside _ _ _ _ k (by omega)
  rfl

theorem committedRAM.earlier (prev : BankCells v m i bank) (before : i < j) (small : j < 64) :
    BankCells v (committedRAM v m j used cap base) i bank := by
  apply prev.keep
  intro k lo hi
  unfold bankAddress at lo hi
  rw [committedRAM, offsetRAM, store_outside _ _ _ _ _ (by omega)]
  have same := bankRecord.keep (v := v) (i := j) (used := used) (base := base)
    (cap := cap) (m := m) k (by unfold bankAddress; omega)
  unfold placedRAM
  split
  · exact (store_outside _ _ _ _ k (by omega)).trans same
  exact same

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

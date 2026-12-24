import WalkRuntimeBanks

/-! Read the default deque as six 32-bit fields, even though the
  compiler initialized it with three doubleword stores. -/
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

private theorem halves {lo hi : Nat} (word : readLE m 8 p = lo + hi*2^32)
    (small : lo < 2^32) : readLE m 4 p = lo ∧ readLE m 4 (p+4) = hi := by
  have split : readLE m 8 p = readLE m 4 p + readLE m 4 (p+4)*2^32 := by
    simp only [readLE, Nat.add_assoc, Nat.reduceAdd]
    omega
  have bound := read_fits m 4 p
  omega

private theorem defaultRecord :
    BankCells v (defaultBankRAM v m workspace) 0 ⟨0,1000,520,520,0⟩ := by
  let a := defaultBankRAM v m workspace
  have first : readLE a 8 (poolBase v) = 0 + 1000 * 2^32 := by
    unfold a defaultBankRAM
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    rw [Nat.zero_add]
    exact read_store _ _ _ _ (by decide)
  have second : readLE a 8 (poolBase v+8) = 0 + 0 * 2^32 := by
    unfold a defaultBankRAM
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  have third : readLE a 8 (poolBase v+16) = 520 + 520 * 2^32 :=
    read_store _ _ _ _ (by decide)
  obtain ⟨offset, cap⟩ := halves first (by decide)
  obtain ⟨start, count⟩ := halves second (by decide)
  obtain ⟨width, stride⟩ := halves third (by decide)
  exact ⟨offset, cap, start, count, width, stride⟩

theorem defaultBankRAM.storage (high : v 2+22576 ≤ v 10)
    (pointer : readLE m 8 (v 10) = workspace) (room : workspace+2046 < 2^64)
    (clear : readLE m 1 (v 2+9720) = 0) :
    BankStorage v (defaultBankRAM v m workspace) [] 0 := by
  refine ⟨⟨by decide, (read_same _ _ ?_).trans clear, ?_⟩, ?_, ?_, by decide, ?_⟩
  · intro k lo hi
    apply defaultBankRAM.outside <;> omega
  · intro i b found
    cases i with
    | zero => cases found; exact defaultRecord
    | succ i => cases found
  · unfold defaultBankRAM poolBase
    iterate 5 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · unfold defaultBankRAM poolBase
    iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  rw [if_pos rfl]
  refine ⟨high, ?_⟩
  have current : readLE (defaultBankRAM v m workspace) 8 (v 10) = workspace :=
    (read_same _ _ (fun k lo hi => defaultBankRAM.outside k (by omega) (by omega)
      (by omega) (by omega))).trans pointer
  rw [current]
  unfold defaultBankRAM poolBase
  iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ room

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

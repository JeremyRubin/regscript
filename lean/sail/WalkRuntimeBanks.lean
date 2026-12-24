import WalkLayoutLocal

/-! Physical bank state needed after the scan. The implicit bank
  occupies one slot and the full arena despite its empty wire table. -/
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

def bankAddress (v : Registers) (i : Nat) := v 2+8184+24 * i

structure BankCells (v : Registers) (m : RAM) (i : Nat) (bank : Bank) : Prop where
  offset : readLE m 4 (bankAddress v i) = bank.offset
  capacity : readLE m 4 (bankAddress v i+4) = bank.capacity
  first : readLE m 4 (bankAddress v i+8) = 0
  count : readLE m 4 (bankAddress v i+12) = bank.count
  width : readLE m 4 (bankAddress v i+16) = bank.width
  stride : readLE m 4 (bankAddress v i+20) = bank.stride

structure BankRows (v : Registers) (m : RAM) (banks : List Bank) : Prop where
  limit : banks.length ≤ 64
  arrays : readLE m 1 (v 2+9720) = (banks.any Bank.array).toNat
  cells : ∀ i bank, banks[i]? = some bank → BankCells v m i bank

def residentBanks (banks : List Bank) :=
  if banks.isEmpty then [⟨0,1000,520,520,0⟩] else banks

def arenaBytes (banks : List Bank) (used : Nat) := if banks.isEmpty then 520000 else used

structure BankStorage (v : Registers) (m : RAM) (banks : List Bank) (used : Nat) : Prop where
  rows : BankRows v m (residentBanks banks)
  count : readLE m 4 (v 2+9724) = (residentBanks banks).length
  size : readLE m 4 (v 2+9732) = arenaBytes banks used
  limit : used ≤ 520000
  lengths : if banks = [] then
      v 2+22576 ≤ v 10 ∧ readLE m 8 (v 2+9744) = readLE m 8 (v 10)+2046
    else readLE m 8 (v 2+9744) = 0

theorem BankCells.keep (data : BankCells v m i bank)
    (same : ∀ k, bankAddress v i ≤ k → k < bankAddress v i+24 → a k = m k) :
    BankCells v a i bank := by
  exact ⟨(read_same _ _ (fun k lo hi => same k lo (by omega))).trans data.offset,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.capacity,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.first,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.count,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.width,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.stride⟩

theorem BankRows.keep (data : BankRows v m banks)
    (same : ∀ k, v 2+8184 ≤ k → k < v 2+9721 → a k = m k) :
    BankRows v a banks := by
  refine ⟨data.limit, (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.arrays, ?_⟩
  intro i b found
  have := data.limit
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  apply (data.cells i b found).keep
  intro k lo hi
  unfold bankAddress at lo hi
  exact same k (by omega) (by omega)

theorem BankStorage.keep (data : BankStorage v m banks used)
    (bankArea : ∀ k, v 2+8184 ≤ k → k < v 2+9752 → a k = m k)
    (external : LocalWrites v a m) : BankStorage v a banks used := by
  refine ⟨data.rows.keep (fun k lo hi => bankArea k lo (by omega)),
    (read_same _ _ (fun k lo hi => bankArea k (by omega) (by omega))).trans data.count,
    (read_same _ _ (fun k lo hi => bankArea k (by omega) (by omega))).trans data.size,
    data.limit, ?_⟩
  rw [read_same _ (v 2+9744) (other := m) (fun k lo hi => bankArea k (by omega) (by omega))]
  have table := data.lengths
  split <;> rename_i test
  · rw [if_pos test] at table
    obtain ⟨high, pointer⟩ := table
    rw [read_same _ _ (other := m) (fun k lo _ => external k (by omega))]
    exact ⟨high, pointer⟩
  rwa [if_neg test] at table

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

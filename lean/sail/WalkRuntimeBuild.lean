import WalkRuntimeRecord

/-! Append one bank without losing earlier records. The sticky byte
  reflects exactly whether any bank in the prefix is an array. -/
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

structure BankBuild (v : Registers) (m : RAM) (banks : List Bank) (n : Nat) : Prop where
  positive : n ≠ 0
  count : readLE m 4 (v 2+9724) = n
  noTable : readLE m 8 (v 2+9744) = 0
  rows : BankRows v m banks

theorem BankBuild.start (small : n ≤ 64) (nonzero : n ≠ 0)
    (empty : readLE m 1 (v 2+9720) = 0) (noTable : readLE m 8 (v 2+9744) = 0) :
    BankBuild v (bankStartRAM v m n) [] n := by
  refine ⟨nonzero, ?_, ?_, by decide, ?_, fun _ _ h => by cases h⟩
  · unfold bankStartRAM
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show n < 2^32 by omega)
  · unfold bankStartRAM
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact noTable
  unfold bankStartRAM
  iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact empty

theorem BankBuild.scratch (built : BankBuild v m banks n) (change : BankScratch v a m) :
    BankBuild v a banks n := by
  refine ⟨built.positive, (read_same _ _ ?_).trans built.count,
    (read_same _ _ ?_).trans built.noTable, built.rows.keep ?_⟩
  all_goals intro k lo hi; apply change <;> omega

theorem BankBuild.bound (built : BankBuild v m banks n) (fits : count+raw/4096 ≤ 255) :
    BankBuild v (boundRAM v m i count raw) banks n := by
  refine ⟨built.positive, (read_same _ _ ?_).trans built.count,
    (read_same _ _ ?_).trans built.noTable, built.rows.keep ?_⟩
  all_goals intro k lo hi; apply boundRAM.keep fits <;> omega

private theorem sticky (small : i < 64) :
    readLE (committedRAM v m i used cap base) 1 (v 2+9720) =
      if 2048 ≤ base then 1 else readLE m 1 (v 2+9720) := by
  rw [committedRAM, offsetRAM, read_disjoint _ _ _ _ _ _ (by omega)]
  unfold placedRAM
  split
  · exact read_store _ _ _ _ (by decide)
  exact read_same _ _ fun k lo hi => bankRecord.keep k (by unfold bankAddress; omega)

theorem BankBuild.append (built : BankBuild v m banks n) (small : banks.length < 64)
    (allowed : bankAllowed used raw cap) :
    BankBuild v (committedRAM v m banks.length used cap (raw%4096))
      (banks ++ [storedBank used raw cap]) n := by
  refine ⟨built.positive, (read_same _ _ ?_).trans built.count,
    (read_same _ _ ?_).trans built.noTable, by simp; omega, ?_, ?_⟩
  · intro k lo hi
    apply committedRAM.keep small <;> omega
  · intro k lo hi
    apply committedRAM.keep small <;> omega
  · have shape := (storedBank.shape (used := used) (cap := cap) allowed.2.1).1
    rw [sticky small, built.rows.arrays, List.any_append]
    by_cases array : 2048 ≤ raw%4096 <;> simp [shape, array]
  intro j b found
  by_cases prev : j < banks.length
  · rw [List.getElem?_append_left prev] at found
    exact committedRAM.earlier (built.rows.cells _ _ found) prev small
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  simp only [List.length_append, List.length_cons, List.length_nil] at bound
  have eq : j = banks.length := by omega
  subst j
  rw [List.getElem?_append_right (by omega), Nat.sub_self] at found
  cases found
  exact committedRAM.cells small allowed

theorem BankBuild.finish {n' : Nat} (built : BankBuild v m banks n)
    (tape : BankTape domain v m program origin addr bytes n' ids used xs)
    (done : banks.length+0 = n) : BankStorage v m banks used := by
  have live : banks.isEmpty = false := by
    have := built.positive
    simp; intro h; subst banks; simp at done; omega
  refine ⟨?_, ?_, ?_, tape.room, ?_⟩
  · simpa [residentBanks, live] using built.rows
  · simpa [residentBanks, live, ← done] using built.count
  · simpa [arenaBytes, live] using tape.offset
  rw [if_neg (by intro nil; subst banks; contradiction)]
  exact built.noTable

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

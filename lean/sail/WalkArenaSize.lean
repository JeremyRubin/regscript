import WalkArenaRead

/-! Any parsed program needs a nonempty arena. An omitted bank table
  requests the default payload. A present table accounts for at least
  one nonzero capacity times a positive stride. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

open ReleaseDirectory (Wire Bank)
variable {xs ys : Wire} {banks : List Bank} {used cost : Nat}

private theorem bankEnd (read : bankSuffix count used xs = some (banks, size, ys)) :
    used ≤ size ∧ (banks ≠ [] → used < size) := by
  induction count generalizing xs used banks with
  | zero =>
    cases read
    simp
  | succ count ih =>
    rw [bankSuffix_step] at read
    simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨⟨raw, cap, rest⟩, _, bank, placed, ⟨bs,last,tail⟩, more, done⟩ := read
    cases done
    rw [bankAllowed.spec] at placed
    split at placed
    · rename_i ok
      cases placed
      obtain ⟨bound, _⟩ := ih more
      have positive := Nat.mul_pos (Nat.pos_of_ne_zero ok.1) ok.2.1.stride.1
      simp only [storedBank] at positive bound ⊢
      exact ⟨by omega, by intro; omega⟩
    contradiction

theorem storageBytes.positive (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    0 < storageBytes dir := by
  simp only [ReleaseDirectory.parse, ReleaseDirectory.layout, bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨⟨_,_⟩, _, ⟨bs,last,rest⟩, table, _, _, ⟨_,_⟩, _, ⟨_,_⟩, _, done⟩ := parsed
  cases done
  have more := (bankEnd table).2
  change 0 < arenaBytes bs last
  cases bs with
  | nil => exact (by decide : 0 < 520000)
  | cons b bs => exact more (by simp)

theorem storageBytes.limit (data : RuntimeDirectory domain v m program origin addr bytes dir) :
    storageBytes dir ≤ 520000 := by
  unfold storageBytes arenaBytes
  split
  · exact Nat.le_refl _
  exact data.storage.limit

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

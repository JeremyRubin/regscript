import WalkExplicitPlan

/-! Keep the unread suffix of the bank table in the parser. A
  successful parse bounds every prefix, even though the assembly
  enforces the cursor limit earlier than the specification. -/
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

open ReleaseDirectory (Bank bankTable)
variable {priorBanks suffix : List Bank} {rest : ReleaseDirectory.Wire}

structure BankPath (program : List UInt8) (hdr : Compute.Header)
    (banks : List Bank) (left used : Nat) (xs : ReleaseDirectory.Wire) : Prop where
  parsed : ∃ rest, Compute.readHeader (program.map UInt8.toFin) = some (hdr,rest) ∧
    bankSuffix hdr.banks 0 rest = (bankSuffix left used xs).map
      (fun (bs,last,tail) => (banks ++ bs,last,tail))
  count : banks.length+left = hdr.banks

theorem BankPath.start (read : Compute.readHeader (program.map UInt8.toFin) = some (hdr,xs)) :
    BankPath program hdr [] hdr.banks 0 xs := by
  refine ⟨⟨xs, read, ?_⟩, by simp⟩
  cases bankSuffix hdr.banks 0 xs <;> rfl

theorem BankPath.push (path : BankPath program hdr banks (left+1) used xs)
    (pair : bankWords xs = some (raw,cap,ys)) (good : bankAllowed used raw cap) :
    BankPath program hdr (banks ++ [storedBank used raw cap]) left
      (used+cap*strideOf (raw%4096)) ys := by
  obtain ⟨⟨rest, read, full⟩, count⟩ := path
  refine ⟨⟨rest, read, full.trans ?_⟩, by simp; omega⟩
  rw [bankSuffix_step, pair]
  simp only [Option.bind_eq_bind, Option.bind_some, bankAllowed.spec, if_pos good]
  unfold storedBank
  dsimp only
  cases bankSuffix left (used+cap*strideOf (raw%4096)) ys <;> simp

theorem BankPath.finish (path : BankPath program hdr banks 0 used xs)
    (fits : (bankIDs banks).length ≤ 255) : BankPrefix program hdr banks used xs := by
  obtain ⟨rest, read, full⟩ := path.parsed
  rw [bankIDs_length] at fits
  exact ⟨⟨rest, read, by simpa [bankSuffix, bankTable] using full⟩, fits⟩

theorem BankPath.required (path : BankPath program hdr banks (left+1) used xs)
    {dir : ReleaseControl.Directory} (ok : ReleaseDirectory.parse program = some (dir,n)) :
    ∃ raw cap ys, bankWords xs = some (raw,cap,ys) ∧ bankAllowed used raw cap ∧
      (bankIDs banks).length+raw/4096 ≤ 255 := by
  obtain ⟨rest, read, full⟩ := path.parsed
  unfold ReleaseDirectory.parse ReleaseDirectory.layout at ok
  rw [read] at ok
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨all,last,tail⟩, parsed, _, quota, _⟩ := ok
  have fits : (all.map Bank.cursorCount).sum ≤ 255 := by
    by_cases good : (all.map Bank.cursorCount).sum ≤ 255
    · exact good
    simp [guard, good, failure] at quota
  obtain ⟨⟨suffix,_,_⟩, suffixRead, same⟩ := Option.map_eq_some_iff.mp (full.symm.trans parsed)
  cases same
  rw [bankSuffix_step] at suffixRead
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at suffixRead
  obtain ⟨⟨raw,cap,ys⟩, pair, b, placed, ⟨bs,_,_⟩, _, bankEq⟩ := suffixRead
  rw [bankAllowed.spec] at placed
  split at placed
  · rename_i good
    cases placed
    cases bankEq
    refine ⟨raw, cap, ys, pair, good, ?_⟩
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, storedBank] at fits
    rw [bankIDs_length]
    omega
  contradiction

theorem BankPath.invalid (path : BankPath program hdr banks (left+1) used xs)
    (bad : ∀ raw cap ys, bankWords xs = some (raw,cap,ys) → bankAllowed used raw cap →
      (bankIDs banks).length+raw/4096 ≤ 255 → False) :
    programDecision program = .inl false := by
  unfold programDecision
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨dir,n⟩ := pair
    obtain ⟨_, _, _, read, allowed, fits⟩ := path.required parsed
    exact (bad _ _ _ read allowed fits).elim

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

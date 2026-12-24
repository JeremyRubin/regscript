import WalkExplicitAdvance

/-! Expose the next pair of ULEBs and the three placement conditions
  in the release parser. The width field carries a separate array bit. -/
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

def storedBank (used raw cap : Nat) : Bank :=
  let base := raw % 4096
  ⟨used, cap, widthOf base + (if decide (2048 ≤ base) then 1024 else 0), strideOf base, raw / 4096⟩

theorem bankIDs_length (banks : List Bank) :
    (bankIDs banks).length = (banks.map Bank.cursorCount).sum := by
  unfold bankIDs
  generalize (0 : Nat) = start
  induction banks generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [List.zipIdx_cons, ih]

theorem bankIDs_snoc (priorBanks : List Bank) (bank : Bank) :
    bankIDs (priorBanks ++ [bank]) =
      bankIDs priorBanks ++ List.replicate bank.cursorCount priorBanks.length.toUInt8 := by
  simp [bankIDs, List.zipIdx_append]

def bankAllowed (used raw cap : Nat) :=
  cap ≠ 0 ∧ validWord (raw % 4096) ∧ used+cap*strideOf (raw % 4096) ≤ 520000

instance (used raw cap : Nat) : Decidable (bankAllowed used raw cap) := by
  unfold bankAllowed; infer_instance

theorem bankAllowed.spec (used raw cap : Nat) :
    ReleaseDirectory.place used raw cap = if bankAllowed used raw cap then some (storedBank used raw cap) else none := by
  let base := raw % 4096
  have test : (0 < layoutWord base ∧ layoutWord base ≤ 1040 ∧ 0 < cap) ↔
      (cap ≠ 0 ∧ validWord base) := by unfold validWord; omega
  have size : (if layoutWord base ≤ 520 then widthOf base else widthOf base + 2) = strideOf base := by
    unfold widthOf strideOf
    split <;> omega
  unfold ReleaseDirectory.place ReleaseDirectory.placeBank
  change Option.map _ (do
    guard (0 < layoutWord base ∧ layoutWord base ≤ 1040 ∧ 0 < cap)
    guard (used + cap * (if layoutWord base ≤ 520 then widthOf base else widthOf base + 2) ≤ 520000)
    return (⟨used,cap,widthOf base + (if decide (2048 ≤ base) then 1024 else 0),(if layoutWord base ≤ 520 then widthOf base else widthOf base + 2),0⟩ : Bank)) = _
  by_cases good : cap ≠ 0 ∧ validWord base
  · simp only [size, guard, if_pos (test.mpr good)]
    by_cases fits : used+cap*strideOf base ≤ 520000
    · rw [if_pos (show bankAllowed used raw cap from ⟨good.1,good.2,fits⟩)]
      simp [fits, storedBank, base]
    rw [if_neg (show ¬bankAllowed used raw cap from fun h => fits h.2.2)]
    simp [fits]
  rw [if_neg (show ¬bankAllowed used raw cap from fun h => good ⟨h.1,h.2.1⟩)]
  simp [guard, test, good]

abbrev bankSuffix := bankTable RegScript.Header.readU32 ReleaseDirectory.place

theorem bankSuffix_step (left used : Nat) (xs : ReleaseDirectory.Wire) :
    bankSuffix (left+1) used xs = (do
      let (raw,cap,ys) ← bankWords xs
      let bank ← ReleaseDirectory.place used raw cap
      let (bs,last,rest) ← bankSuffix left (used + cap*bank.stride) ys
      return (bank::bs,last,rest)) := by
  unfold bankSuffix bankWords
  rw [bankTable]
  cases RegScript.Header.readU32 xs with
  | none => rfl
  | some pair =>
    obtain ⟨raw,ys⟩ := pair
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases RegScript.Header.readU32 ys <;> rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

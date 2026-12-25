import WalkDescriptorExtended

/-! The machine checks for a leading alias before reading any extension.
  The release parser defers that check to the body split. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}

open NanoBase.DirectorySpans

theorem tagExtension (n : Nat) (xs : ReleaseDirectory.Wire) :
    extension n xs =
      if n%16 ≠ 15 then some (⟨n/16,n%16,0⟩,xs)
      else extendedField ⟨n/16,n%16,0⟩ xs := by
  simp only [extension, ReleaseDirectory.descriptor, bind, Option.bind_some]
  split
  · rfl
  cases xs with
  | nil => rfl
  | cons b xs =>
    have test : (b.val/16 ≠ 0 ∨ b.val%16 = 15) ↔ ¬ b.val < 15 := by omega
    by_cases invalid : b.val < 15
    · simp only [ReleaseDirectory.octet, Option.bind_some, guard, test, invalid,
        not_true_eq_false, ↓reduceIte, extendedField]
      rfl
    simp only [ReleaseDirectory.octet, Option.bind_some, guard, test, invalid,
      not_false_eq_true, ↓reduceIte, extendedField, maskResult]
    split
    · rfl
    cases xs with
    | nil => rfl
    | cons lo xs =>
      cases xs with
      | nil => rfl
      | cons hi xs =>
        by_cases ok : validMask (lo.val+256*hi.val)
        · simp [explicitMask, ok, validMask] at *
        simp [explicitMask, ok, validMask, failure] at *

theorem extensionSize (found : extension n xs = some (field,ys)) : field.size = n/16 := by
  rw [tagExtension] at found
  split at found
  · cases found; rfl
  cases xs with
  | nil => cases found
  | cons b xs =>
    rw [extendedField] at found
    split at found
    · cases found
    unfold maskResult at found
    split at found
    · cases found; rfl
    unfold explicitMask at found
    split at found
    · dsimp only at found
      split at found <;> cases found
      rfl
    cases found

def checkedDescriptor (first : Bool) (xs : ReleaseDirectory.Wire) :=
  (ReleaseDirectory.descriptor RegScript.Header.readU32 ReleaseDirectory.octet xs).filter
    fun entry => !(first && entry.1.size == 0)

theorem checkedWord (parsed : RegScript.Header.readU32 xs = some (n,ys)) :
    checkedDescriptor first xs =
      if first = true ∧ n/16 = 0 then none else extension n ys := by
  rw [checkedDescriptor, descriptor_eq, parsed, Option.bind_some]
  change Option.filter _ (extension n ys) = _
  cases read : extension n ys with
  | none => simp
  | some pair =>
    obtain ⟨field, rest⟩ := pair
    have sizeEq := extensionSize read
    cases first <;> simp [Option.filter_some, sizeEq]
    split <;> split <;> first | rfl | omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

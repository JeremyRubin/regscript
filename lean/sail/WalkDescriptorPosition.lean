import WalkDescriptorTagCode

/-! The first descriptor uses stack-relative stores. Subsequent iterations
  address the row from its arity byte, eighteen bytes past the size. -/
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

structure Position (v w : Registers) (first : Bool) (i : Nat) : Prop where
  sp : w 2 = v 2
  wordSlot : w 20+832 = v 2+10560
  small : i < 255
  zero : first = true → i = 0
  later : first = false →
    w 21 = row v i+26 ∧ w 22 = 15 ∧ w 23 = 32767 ∧ w 24 = 2^64-1

theorem Position.after (p : Position v w first i) (same : Restores w t) :
    Position v t first i := by
  refine ⟨(same 2 (by decide) rfl).trans p.sp,
    by rw [same 20 (by decide) rfl]; exact p.wordSlot, p.small, p.zero, ?_⟩
  intro later
  rw [same 21 (by decide) rfl, same 22 (by decide) rfl,
    same 23 (by decide) rfl, same 24 (by decide) rfl]
  exact p.later later

theorem Position.slots (p : Position v w first i) (bounds : FieldBounds domain v origin len) :
    tagSizeSlot rv first w = row v i+8 ∧ maskSlot rv first w = row v i+24 ∧
      aritySlot rv first w = row v i+26 := by
  have := bounds.room
  have := p.small
  have room : row v i+27 < 2^64 := by unfold row; omega
  unfold tagSizeSlot maskSlot aritySlot
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, (p.later rfl).1]
    change (row v i+26+(2^64-18)) % 2^64 = _ ∧ (row v i+26+(2^64-2)) % 2^64 = _ ∧
      (row v i+26+0) % 2^64 = _
    omega
  simp only [↓reduceIte, p.sp, p.zero rfl, row]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

theorem Position.wordAddress (p : Position v w first i) (bounds : FieldBounds domain v origin len) :
    rv.plus (w 20) 832 = v 2+10560 := by
  have := bounds.room
  have := p.wordSlot
  exact (Nat.mod_eq_of_lt (show w 20+832 < 2^64 by omega)).trans p.wordSlot

theorem FieldBounds.wordMapped (bounds : FieldBounds domain v origin len) :
    Mapped domain 4 (v 2+10560) :=
  fun k lo hi => bounds.stack k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

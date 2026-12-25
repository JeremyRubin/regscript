import WalkDescriptorTag

/-! Bound temporary writes to the cursor and the four destination slots.
  Row writes are separate so subsequent reads preserve provisional fields. -/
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

def ScratchByte (v : Registers) (k : Nat) :=
  k = v 2+8 ∨ (v 2+10080 ≤ k ∧ k < v 2+10089) ∨
    (v 2+10560 ≤ k ∧ k < v 2+10564) ∨ k = v 2+18392

def TempWrites (v : Registers) (a m : RAM) :=
  ∀ k, ¬ ScratchByte v k → a k = m k

def WithinRow (v : Registers) (i : Nat) (a m : RAM) :=
  ∀ k, k < row v i+8 ∨ row v i+27 ≤ k → a k = m k

def DescriptorWrites (v : Registers) (i : Nat) (a m : RAM) :=
  ∀ k, ¬ ScratchByte v k → (k < row v i+8 ∨ row v i+27 ≤ k) → a k = m k

theorem FieldResult.temps
    (change : FieldResult v m a origin len (v 2+part.offset) part.width result) :
    TempWrites v a m := by
  intro k outside
  unfold ScratchByte at outside
  apply change.writes k (by omega)
  cases part <;> simp only [FieldPart.width, FieldPart.offset, reduceCtorEq, ↓reduceIte] <;> omega

theorem TempWrites.descriptor (change : TempWrites v a m) : DescriptorWrites v i a m :=
  fun k h _ => change k h

theorem WithinRow.descriptor (change : WithinRow v i a m) : DescriptorWrites v i a m :=
  fun k _ h => change k h

theorem DescriptorWrites.chain (b : DescriptorWrites v i z a) (c : DescriptorWrites v i a m) :
    DescriptorWrites v i z m :=
  fun k h d => (b k h d).trans (c k h d)

theorem WithinRow.keepReader (change : WithinRow v i a m) (small : i < 255)
    (bounds : FieldBounds domain v origin len) (h : FieldReader v m origin len xs) :
    FieldReader v a origin len xs := by
  have := bounds.apart
  apply h.keep
  intro k inside
  unfold programReader at inside
  exact change k (by unfold row; omega)

theorem TempWrites.cells (change : TempWrites v a m) (small : i < 255)
    (h : DescriptorCells v m i field) : DescriptorCells v a i field := by
  refine ⟨(read_same _ _ ?_).trans h.width, (read_same _ _ ?_).trans h.mask,
    (read_same _ _ ?_).trans h.arity⟩
  all_goals
    intro k lo hi
    unfold row at lo hi
    exact change k (by unfold ScratchByte; omega)

theorem composeSaved (a : Restores w t) (b : Restores t u) : Restores w u :=
  fun k ne quiet => (b k ne quiet).trans (a k ne quiet)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

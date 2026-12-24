import WalkHeaderCountCode

/-! The first descriptor overlaps the temporary header. The caller
  consumes the counts before reusing the storage for that descriptor. -/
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
variable {caller : Registers} {total : Nat}
variable {batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {take cost : Nat} {plan : NanoBase.DirectorySpans.Plan}
variable {hdr : Compute.Header} {banks : List ReleaseDirectory.Bank} {used : Nat}
variable {implicitBank : Bool} {banksLeft offset cap codeWord cursor : Nat}
variable {workspace : Nat}
variable {action : Bool ⊕ ReleaseControl.Directory}
variable {piece : LayoutRead} {amount : Option Nat} {h : Nat}
variable {portion : Option (Option Nat × ReleaseDirectory.Wire)}
variable {parsedHeader : Option (Compute.Header × ReleaseDirectory.Wire)}

def HeaderWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2+24 ∨ v 2+36 ≤ k) → (k < v 2+10080 ∨ v 2+10088 ≤ k) →
    k ≠ v 2+10560 → k ≠ v 2+18392 → a k = m k

theorem HeaderWrites.trans (head : HeaderWrites v a m) (tail : HeaderWrites v z a) :
    HeaderWrites v z m := fun k d c r x => (tail k d c r x).trans (head k d c r x)

theorem HeaderWrites.localOnly (write : HeaderWrites v a m) : LocalWrites v a m := by
  intro k outside
  apply write <;> omega

theorem HeaderWrites.outside (write : HeaderWrites v a m) (safe : OutsideFields v size addr) :
    ∀ k, addr ≤ k → k < addr+size → a k = m k := by
  intro k lo hi
  unfold OutsideFields at safe
  apply write <;> omega

theorem HeaderWrites.frame (write : HeaderWrites v a m) (saved : DequeFrame domain v w caller pc m) :
    DequeFrame domain v w caller pc a :=
  saved.keepSaved fun k high => write.localOnly k (by omega)

theorem FieldResult.headerWrites
    (result : FieldResult v m a origin len (v 2+piece.offset) piece.width (piece.parse xs))
    (isHeader : piece = .tag ∨ piece = .contribution ∨ piece = .routines) :
    HeaderWrites v a m := by
  intro k dst cursor tag routines
  apply result.writes k cursor
  rcases isHeader with rfl | rfl | rfl <;>
    simp only [LayoutRead.offset, LayoutRead.width, LayoutRead.useWord,
      Bool.false_eq_true, ↓reduceIte] <;> omega

def HeaderStore (v : Registers) (a m : RAM) := ∀ k, k < v 2+24 ∨ v 2+36 ≤ k → a k = m k

theorem HeaderStore.writes (change : HeaderStore v a m) : HeaderWrites v a m :=
  fun k h _ _ _ => change k h

theorem HeaderStore.keepReader (change : HeaderStore v a m) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs) : FieldReader v a origin len xs := by
  have := bounds.apart
  apply input.keep
  intro k inside
  unfold programReader at inside
  exact change k (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

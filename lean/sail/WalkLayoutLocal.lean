import WalkLayoutImplicit

/-! Project the precise table and scratch write sets onto the live stack
  interval. The caller frame, machine and program can use that bound. -/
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

def LocalWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-4000 ∨ v 2+18396 ≤ k) → a k = m k

theorem LocalWrites.trans (head : LocalWrites v a m) (tail : LocalWrites v z a) :
    LocalWrites v z m := fun k h => (tail k h).trans (head k h)

theorem BankWrites.localOnly (writes : BankWrites v a m) : LocalWrites v a m := by
  intro k outside
  apply writes <;> omega

theorem FieldsWritten.localOnly (writes : FieldsWritten v 0 a m) : LocalWrites v a m :=
  fun k h => writes k (by unfold ScratchByte; omega) (by intro j _ bound; unfold row; omega)

theorem SpanWrites.localOnly (writes : SpanWrites v 0 a m) : LocalWrites v a m :=
  fun k h => writes k (by omega) (by intro j _ bound; unfold row; omega)

theorem SpanChanges.localOnly (writes : SpanChanges v (v 2+8) a m) : LocalWrites v a m :=
  fun k h => writes k (by omega) (by omega)

theorem RowChanges.localOnly (writes : RowChanges v 0 n a (installed v m))
    (state : v 12 = v 2+10560) (small : n ≤ 255) : LocalWrites v a m := by
  intro k h
  rw [writes k (by omega) (by omega) (by intro j _ bound; unfold row; omega)]
  exact store_outside _ _ _ _ _ (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

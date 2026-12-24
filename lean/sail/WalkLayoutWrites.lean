import WalkLayoutDefault

/-! Writes allowed during bank setup. The original routine count and
  active call depth must survive both paths, as must the caller frame. -/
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

def BankWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2+8184 ∨ v 2+9728 ≤ k) → (k < v 2+9732 ∨ v 2+10032 ≤ k) →
    (k < v 2+10080 ∨ v 2+10088 ≤ k) → (k < v 2+10560 ∨ v 2+10564 ≤ k) →
    (k < v 2+18392 ∨ v 2+18396 ≤ k) → a k = m k

theorem BankWrites.trans (head : BankWrites v a m) (tail : BankWrites v z a) :
    BankWrites v z m := fun k h d r x y => (tail k h d r x y).trans (head k h d r x y)

theorem BankWrites.outside (write : BankWrites v a m) (safe : OutsideFields v size addr) :
    ∀ k, addr ≤ k → k < addr+size → a k = m k := by
  unfold OutsideFields at safe
  intro k lo hi
  apply write <;> omega

theorem BankWrites.frame (write : BankWrites v a m) (saved : DequeFrame domain v w caller pc m) :
    DequeFrame domain v w caller pc a :=
  saved.keepSaved fun k high => write k (by omega) (by omega) (by omega) (by omega) (by omega)

theorem BankState.keep (data : BankState domain v m program origin addr bytes n) (write : BankWrites v a m)
    (bounds : FieldBounds domain v origin program.length) :
    BankState domain v a program origin addr bytes n := by
  have wire : OutsideFields v program.length origin := bounds.apart
  refine ⟨data.source.keepImages (write.outside wire) (write.outside data.constants), data.constants,
    ⟨data.machine.toRegion, (read_same _ _ (write.outside data.pool)).trans data.machine.read⟩,
    data.pool, (read_same _ _ ?_).trans data.count, (read_same _ _ ?_).trans data.calls,
    (read_same _ _ ?_).trans data.masksClear⟩
  all_goals
    intro k lo hi
    apply write <;> omega

theorem defaultBankRAM.outside (k : Nat)
    (bank : k < v 2+8184 ∨ v 2+8208 ≤ k)
    (count : k < v 2+9724 ∨ v 2+9728 ≤ k)
    (size : k < v 2+9732 ∨ v 2+9736 ≤ k)
    (ptr : k < v 2+9744 ∨ v 2+9752 ≤ k) :
    defaultBankRAM v m workspace k = m k := by
  unfold defaultBankRAM poolBase
  iterate 6 rw [store_outside _ _ _ _ _ (by omega)]

theorem defaultBankRAM.writes : BankWrites v (defaultBankRAM v m workspace) m := by
  intro k b d _ _ _
  apply defaultBankRAM.outside <;> omega

theorem defaultBankRAM.readerInput (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs) :
    FieldReader v (defaultBankRAM v m workspace) origin len xs := by
  have := bounds.apart
  apply input.keep
  intro k inside
  unfold programReader at inside
  apply defaultBankRAM.outside <;> omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

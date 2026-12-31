import WalkNative
import WalkFrame

/-! Scan may write its 256-byte stack window, the reader limit and
  cursor, continuation slots and the two depths. The data pointer,
  ordinals and definition flag must survive every step. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def ScanChanges (v : Registers) (a m : RAM) :=
  ∀ i, (i < v 2-4000 ∨ v 2 ≤ i) → (i < v 12+8 ∨ v 12+456 ≤ i) →
    (i < v 12+460 ∨ v 12+468 ≤ i) → a i = m i

variable {domain : Nat → Prop} {v : Registers} {pc p len n j pos parent : Nat}
  {m a z : RAM} {b : UInt8} {bs : List UInt8}

theorem ScanChanges.trans (after : ScanChanges v z a) (before : ScanChanges v a m) :
    ScanChanges v z m :=
  fun i sp range count => (after i sp range count).trans (before i sp range count)

theorem Outside.scanChanges (same : Outside v a m) : ScanChanges v a m :=
  fun i sp range _ => same i sp (by omega)

theorem ScanChanges.spills (h : Caller domain v pc p len) : ScanChanges v (saved v m) m := by
  have := h.top
  intro i sp _ _
  apply Spill.untouched_byte
  intro x mem
  have := WalkBatch.spills x mem
  omega

theorem ScanChanges.consumed (h : Caller domain v pc p len) :
    ScanChanges v (WalkBatch.consumed v len b bs m) m := by
  intro i sp range count
  rw [WalkBatch.consumed, OperandReader.advance, store_outside _ _ _ _ _ (by omega)]
  exact ScanChanges.spills h i sp range count

theorem ScanChanges.adjacent (h : Caller domain v pc p len) :
    ScanChanges v (storeLE (saved v m) 8 (v 12+8) pos) m := by
  intro i sp range count
  rw [store_outside _ _ _ _ _ (by omega)]
  exact ScanChanges.spills h i sp range count

theorem ScanChanges.restore (same : ScanChanges v a m) :
    ScanChanges v (restoreRange v n parent pos a) m := by
  intro i sp range count
  unfold restoreRange
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]
  exact same i sp range count

theorem ScanChanges.unloop (h : Caller domain v pc p len) (small : n < 36) :
    ScanChanges v (WalkBatch.unloop v n j m) m := by
  intro i sp range count
  rw [WalkBatch.unloop, counted, store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]
  exact ScanChanges.spills h i sp range count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

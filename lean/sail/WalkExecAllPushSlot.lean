import PushRun
import RegScript.BankPlan

/-! Slot footprints include unused payload capacity and the length
  word, whether inline or in the side table. They exclude every
  other slot, even for a wrapped queue. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp

variable {domain : Nat → Prop} {m a : RAM} {machine out pool lengths arena first i j k : Nat}
  {bank : ReleaseMachine.Bank} {b c : ReleaseDirectory.Bank} {xs : List UInt8}

def SlotByte (b : ReleaseDirectory.Bank) (lengths arena i k : Nat) :=
  (slotPtr arena b i ≤ k ∧ k < slotPtr arena b i+b.stride) ∨
  (lengths ≠ 0 ∧ lengths+2 * i ≤ k ∧ k < lengths+2 * i+2)

theorem Bank.otherSlot (data : Bank domain m pool lengths arena bank b first)
    (valid : i < b.capacity) (live : j < b.capacity) (different : i ≠ j)
    (byte : SlotByte b lengths arena j k) :
    ¬SlotByte b lengths arena i k := by
  have dst := Nat.mul_le_mul_right b.stride valid
  have src := Nat.mul_le_mul_right b.stride live
  rw [Nat.succ_mul] at dst src
  unfold SlotByte slotPtr at byte ⊢
  have side : lengths = 0 ∨ lengths + 2*b.capacity ≤ arena ∨
      arena+b.offset+b.capacity*b.stride ≤ lengths :=
    (Classical.em _).imp id data.side
  rcases Nat.lt_or_gt_of_ne different with lt | gt
  · have := Nat.mul_le_mul_right b.stride lt
    rw [Nat.succ_mul] at this
    omega
  have := Nat.mul_le_mul_right b.stride gt
  rw [Nat.succ_mul] at this
  omega

theorem SlotByte.later (byte : SlotByte c 0 arena j k) (valid : i < b.capacity)
    (sorted : b.endOffset ≤ c.offset) : ¬SlotByte b 0 arena i k := by
  have dst := Nat.mul_le_mul_right b.stride valid
  rw [Nat.succ_mul] at dst
  rw [ReleaseDirectory.Bank.endOffset, Nat.mul_comm b.stride] at sorted
  simp only [SlotByte, slotPtr, ne_eq, not_true_eq_false, false_and, or_false] at byte ⊢
  omega

theorem Bank.oldByte (data : Bank domain m pool lengths arena bank b first)
    (free : bank.values.length < b.capacity) (live : j < bank.values.length)
    (byte : SlotByte b lengths arena (Deque.index first j b.capacity) k) :
    ¬SlotByte b lengths arena (Deque.index first bank.values.length b.capacity) k := by
  apply data.otherSlot (wrapped.small data.row.cursor free)
    (wrapped.small data.row.cursor (Nat.lt_trans live free)) _ byte
  have := data.row.cursor
  unfold Deque.index
  split <;> split <;> omega

theorem Bank.outside (data : Bank domain m pool lengths arena bank b first)
    (fits : xs.length ≤ b.width) (away : ¬SlotByte b lengths arena i k) :
    Outside b lengths i (slotPtr arena b i) xs.length k := by
  have bound := data.slotBound (i := i) fits
  dsimp only at bound
  have stride := data.stride
  unfold SlotByte at away
  unfold Outside header
  by_cases side : lengths = 0
  · by_cases fixed : b.stride = b.width
    · simp only [fixedWidth, side, fixed, and_self, ↓reduceIte, payloadPtr, ne_eq,
        not_true_eq_false, and_false, true_or, true_and] at bound ⊢
      omega
    rw [if_pos ⟨side, fixed⟩] at stride
    simp only [side, fixed, payloadPtr, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at bound ⊢
    omega
  simp only [side, payloadPtr, false_and, ↓reduceIte] at bound ⊢
  omega

theorem Bank.keepStored (data : Bank domain m pool lengths arena bank b first)
    (fits : xs.length ≤ b.width)
    (old : Stored domain m machine out lengths i (slotPtr arena b i) b xs)
    (same : ∀ k, SlotByte b lengths arena i k → a k = m k) :
    Stored domain a machine out lengths i (slotPtr arena b i) b xs := by
  have bound := data.slotBound (i := i) fits
  dsimp only at bound
  cases old with
  | table present room mapped size input away clear =>
    rw [payloadPtr, if_neg (fun h => present h.1)] at bound
    exact .table present room mapped
      ((read_same _ _ fun k lo hi => same k (.inr ⟨present, lo, hi⟩)).trans size)
      (input.keep fun k lo hi => same k (.inl (by omega))) away clear
  | fixed absent fixed size input away clear =>
    exact .fixed absent fixed size (input.keep fun k lo hi => same k (.inl (by omega))) away clear
  | prefixed absent varies mapped size input away clear =>
    rw [payloadPtr, if_pos ⟨absent, varies⟩] at bound
    exact .prefixed absent varies mapped
      ((read_same _ _ fun k lo hi => same k (.inl (by omega))).trans size)
      (input.keep fun k lo hi => same k (.inl (by omega))) away clear

/-- The row determines the addressing fields used by rs_source. It
    need not fix the extra cursor count in the admission descriptor. -/
theorem Bank.values (data : Bank domain m pool lengths arena bank b first)
    {next : Nat} (cells : Cells domain m machine out pool arena lengths bank c next)
    (live : bank.values[j]? = some xs) :
    let i := Deque.index first j b.capacity
    Stored domain m machine out lengths i (slotPtr arena b i) b xs := by
  have old := cells.values _ _ live
  have start := cells.data.start.symm.trans data.row.start
  have capacity := cells.data.capacity.symm.trans data.row.capacity
  have stride := cells.data.stride.symm.trans data.row.stride
  have off := cells.data.offset.symm.trans data.row.offset
  have width := cells.data.width.symm.trans data.row.width
  dsimp only [slotPtr] at old ⊢
  rw [start, capacity, off, stride] at old
  cases old with
  | table present room mapped len input safe clear =>
    exact .table present room mapped len input safe clear
  | fixed absent fixed len input safe clear =>
    exact .fixed absent (by rwa [← stride, ← width]) (width.symm.trans len) input safe clear
  | prefixed absent varies mapped len input safe clear =>
    exact .prefixed absent (by rwa [← stride, ← width]) mapped len input safe clear

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp

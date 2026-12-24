import PushLength
import SourceBankMemory

/-! Pushing needs a stronger witness than reading a live cell.
  The model shape must agree with the row, and the next slot must
  fit its payload and length without touching the live slots. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {m a : RAM}
  {pool lengths arena first i j : Nat} {bank : ReleaseMachine.Bank}
  {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure Bank (domain : Nat → Prop) (m : RAM) (pool lengths arena : Nat)
    (bank : ReleaseMachine.Bank) (b : ReleaseDirectory.Bank) (first : Nat) : Prop where
  row : SourceOp.Row domain m pool arena b first bank.values.length
  shape : bank.shape = ⟨b.width, b.capacity, decide (fixedWidth lengths b ≠ 1)⟩
  stride : b.width + (if lengths = 0 ∧ b.stride ≠ b.width then 2 else 0) ≤ b.stride
  side : lengths ≠ 0 → lengths + 2*b.capacity ≤ arena ∨ arena+b.offset+b.capacity*b.stride ≤ lengths

theorem Bank.capacity (data : Bank domain m pool lengths arena bank b first) :
    bank.shape.capacity = b.capacity := by rw [data.shape]

theorem Bank.accepts (data : Bank domain m pool lengths arena bank b first) :
    bank.shape.accepts xs = true ↔ Accepts lengths b xs.length := by
  simp only [data.shape, BankStorage.Shape.accepts, Accepts, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  by_cases eq : fixedWidth lengths b = 1 <;> simp [eq]

theorem Bank.keep (data : Bank domain m pool lengths arena bank b first)
    (same : ∀ k, pool ≤ k → k < pool+24 → a k = m k) :
    Bank domain a pool lengths arena bank b first := by
  have row := data.row
  refine ⟨⟨row.room, row.mapped, ?_, ?_, ?_, ?_, ?_, ?_, row.cursor, row.live,
    row.positive, row.limit, row.space⟩, data.shape, data.stride, data.side⟩
  all_goals
    refine (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans ?_
  exact row.offset
  exact row.capacity
  exact row.start
  exact row.countEq
  exact row.width
  exact row.stride

theorem Bank.slotBound (data : Bank domain m pool lengths arena bank b first)
    (size : xs.length ≤ b.width) :
    let dest := SourceOp.slotPtr arena b i
    SourceOp.payloadPtr b lengths dest + xs.length ≤ dest+b.stride := by
  have := data.stride
  unfold SourceOp.payloadPtr
  split
  · rename_i hdr
    rw [if_pos hdr] at this
    omega
  omega

theorem Bank.apart (data : Bank domain m pool lengths arena bank b first)
    (inRow : i < b.capacity) (inRow' : j < b.capacity) (diff : i ≠ j)
    (size : xs.length ≤ b.width) :
    let dest := SourceOp.slotPtr arena b i
    let p := SourceOp.payloadPtr b lengths (SourceOp.slotPtr arena b j)
    fixedWidth lengths b = 1 ∨ p+xs.length ≤ header lengths i dest ∨ header lengths i dest+2 ≤ p := by
  have bound := data.slotBound (i := j) size
  dsimp only at bound
  have room := Nat.mul_le_mul_right b.stride inRow'
  rw [Nat.succ_mul] at room
  dsimp only [SourceOp.slotPtr, SourceOp.payloadPtr, header] at bound ⊢
  have := data.stride
  by_cases side : lengths = 0
  · by_cases eq : b.stride = b.width
    · left; simp [fixedWidth, side, eq]
    simp only [side, ne_eq, eq, not_false_eq_true, and_self, ↓reduceIte] at bound ⊢
    rcases Nat.lt_or_gt_of_ne diff with lt | gt
    · have := Nat.mul_le_mul_right b.stride lt
      rw [Nat.succ_mul] at this
      omega
    have := Nat.mul_le_mul_right b.stride gt
    rw [Nat.succ_mul] at this
    omega
  have := data.side side
  simp only [side, false_and, ↓reduceIte] at bound ⊢
  omega

theorem Bank.fresh (data : Bank domain m pool lengths arena bank b first)
    (free : bank.values.length < b.capacity) (live : j < bank.values.length)
    (size : xs.length ≤ b.width) :
    let i := Deque.index first bank.values.length b.capacity
    let dest := SourceOp.slotPtr arena b i
    let pos := Deque.index first j b.capacity
    let p := SourceOp.payloadPtr b lengths (SourceOp.slotPtr arena b pos)
    fixedWidth lengths b = 1 ∨ p+xs.length ≤ header lengths i dest ∨ header lengths i dest+2 ≤ p := by
  apply data.apart (SourceOp.wrapped.small data.row.cursor free)
    (SourceOp.wrapped.small data.row.cursor (Nat.lt_trans live free)) _ size
  have := data.row.cursor
  unfold Deque.index
  split <;> split <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp

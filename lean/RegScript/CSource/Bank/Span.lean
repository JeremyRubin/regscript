import RegScript.CSourceBankStorage
import RegScript.CSource.Bank.Write

namespace RegScript.CSource.BankAddress
open DeclaredBanks (slotCode slot_code)

/-- C first adds the bank offset to the arena pointer, then adds a
32-bit product. The whole slot must fit in this particular bank. The
forward position may equal capacity when overwriting a full ring. -/
theorem slot_span (base first forward capacity stride : UInt32)
    (positive : 0 < stride.toNat) (valid : first < capacity) (live : forward ≤ capacity)
    (layout : base.toNat + capacity.toNat * stride.toNat ≤ 522000) :
    let i := Deque.indexCode.eval first forward capacity
    let start := slotCode.eval base.toNat stride.toNat i.toNat
    start = base.toNat + (i * stride).toNat ∧
    start = base.toNat + Deque.index first.toNat forward.toNat capacity.toNat * stride.toNat ∧
    base.toNat ≤ start ∧ start + stride.toNat ≤ base.toNat + capacity.toNat * stride.toNat := by
  have cap : capacity.toNat ≤ 522000 := by
    have := Nat.mul_le_mul_left capacity.toNat positive
    rw [Nat.mul_one] at this
    omega
  rw [UInt32.lt_iff_toNat_lt] at valid
  rw [UInt32.le_iff_toNat_le] at live
  have index := Deque.physical_index first forward capacity valid live (by omega)
  have lt := Deque.index_lt valid live
  have room := Nat.mul_le_mul_right stride.toNat lt
  rw [Nat.succ_mul] at room
  dsimp only
  rw [slot_code]
  simp only [RestrictedC.slotProgram, RestrictedC.OffsetExpr.eval, UInt32.toNat_mul, index]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [true_and]
  omega

/-- A live BWRITE age selects a full slot inside the bank, even if the
oldest element has moved past the start of the backing array. -/
theorem write_span (base first count capacity stride : UInt32) (age : UInt64)
    (positive : 0 < stride.toNat) (valid : first < capacity) (used : count ≤ capacity)
    (live : age < count.toUInt64) (layout : base.toNat + capacity.toNat * stride.toNat ≤ 522000) :
    let i := Deque.indexCode.eval first (count - 1 - age.toUInt32) capacity
    let start := base.toNat + (i * stride).toNat
    start = base.toNat + Deque.index first.toNat (count.toNat - 1 - age.toNat) capacity.toNat *
      stride.toNat ∧
    base.toNat ≤ start ∧ start + stride.toNat ≤ base.toNat + capacity.toNat * stride.toNat := by
  obtain ⟨distance,inside⟩ := DeclaredBankOps.store_position age count live
  have fits : count - 1 - age.toUInt32 ≤ capacity :=
    UInt32.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_lt (UInt32.lt_iff_toNat_lt.mp inside))
      (UInt32.le_iff_toNat_le.mp used))
  obtain ⟨exactMul,offset,bounds⟩ := slot_span base first _ capacity stride positive valid fits layout
  rw [distance] at offset
  dsimp only
  rw [← exactMul]
  exact ⟨offset,bounds⟩

end RegScript.CSource.BankAddress

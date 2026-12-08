import RegScript.Common

namespace RegScript.VM

/-- Encode a failed debit just above the largest C work balance. The
exported scalar function is also the oracle linked into the C proof. -/
@[export regscript_debit_remaining]
def debitRemaining (remaining : UInt32) (charge : UInt64) : UInt64 :=
  if charge ≤ remaining.toUInt64 then remaining.toUInt64 - charge else 0x100000000

theorem debitRemaining_correct (st : Machine) (remaining : UInt32) (charge : UInt64)
    (balance : st.work = remaining.toNat) :
    let result := debitRemaining remaining charge
    st.debit charge.toNat =
      if result = 0x100000000 then none else some {st with work := result.toNat} := by
  by_cases fits : charge ≤ remaining.toUInt64
  · have le : charge.toNat ≤ remaining.toNat := by simpa using UInt64.le_iff_toNat_le.mp fits
    have exactSub := UInt64.toNat_sub_of_le _ _ fits
    rw [UInt32.toNat_toUInt64] at exactSub
    have noSentinel : remaining.toUInt64 - charge ≠ 0x100000000 := by
      intro eq
      have lim := remaining.toNat_lt
      rw [eq] at exactSub
      change 4294967296 = _ at exactSub
      omega
    simp [debitRemaining, Machine.debit, fits, balance, le, noSentinel, exactSub]
  · have large : ¬ charge.toNat ≤ remaining.toNat := by
      simpa [UInt64.le_iff_toNat_le] using fits
    simp [debitRemaining, Machine.debit, fits, balance, large]

end RegScript.VM

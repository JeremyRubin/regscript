import Link.Image
import RegScript.RVSpills

/-! The linked memcmp entry is at 0x4000c. Both arguments must be
  readable for the same length and may alias. The caller tests the
  sign-extended C int in a0 for equality to zero with seqz at XLEN. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

structure CompareCall (domain : Nat → Prop) (w : Registers) (pc : Nat) : Prop where
  link : w 1 = address pc
  nonempty : w 12 ≠ 0
  room : w 10+w 12 ≤ 2^64
  left : Mapped domain (w 12) (w 10)
  bound : w 11+w 12 ≤ 2^64
  right : Mapped domain (w 12) (w 11)

structure CompareResult (m : RAM) (w t : Registers) : Prop where
  signed : t 10 = rv.signed 32 (rv.low (t 10))
  zero : rv.low (t 10) = 0 ↔ ∀ i < w 12, readLE m 1 (w 10 + i) = readLE m 1 (w 11 + i)

variable {w t : Registers} {m : RAM}

theorem CompareResult.equal (result : CompareResult m w t) :
    t 10 = 0 ↔ ∀ i < w 12, readLE m 1 (w 10 + i) = readLE m 1 (w 11 + i) := by
  rw [← result.zero]
  constructor
  · intro h
    rw [h]
    rfl
  intro h
  exact result.signed.trans (by rw [h]; rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link

import Link.Image
import RegScript.RVSpills

/-! The linked memcmp entry is at 0x4000c. Both arguments must be
  readable for the same length and may alias. The zero test in equalities and
  the signed branch in sorted TapBranch pairs both use a0 at XLEN. -/
namespace RegScript.RV64.SailProof

noncomputable section

namespace Libc

/-- A zero result for equal ranges, or an exact witness to the first
mismatch. The subtraction fits both the RV64 register and the signed C int. -/
def Compared (m : RAM) (p q n result : Nat) : Prop :=
  (result = 0 ∧ ∀ i < n, readLE m 1 (p + i) = readLE m 1 (q + i)) ∨
    ∃ i < n, (∀ j < i, readLE m 1 (p + j) = readLE m 1 (q + j)) ∧
      readLE m 1 (p + i) ≠ readLE m 1 (q + i) ∧
      result = sub (readLE m 1 (p + i)) (readLE m 1 (q + i)) ∧
      (BitVec.ofNat 32 result).toInt =
        (readLE m 1 (p + i) : Int) - (readLE m 1 (q + i) : Int)

end Libc

namespace Link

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
  detail : Libc.Compared m (w 10) (w 11) (w 12) (t 10)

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

end Link

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof

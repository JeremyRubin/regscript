import RegScript.CurveP521

namespace RegScript.VM.CurveP521

set_option exponentiation.threshold 600

/-- Little-endian 64-bit digit. The ninth digit of a canonical P-521 field
element occupies nine bits. Only proofs use this unbounded representation. -/
noncomputable def digit (n i : Nat) : UInt64 := UInt64.ofNat (n / 2^(64*i))

/-- The even-y choice used when lifting an x-only key in Schnorr.verify. -/
noncomputable def evenRepresentative (y : Nat) : Nat := if y % 2 = 1 then prime - y else y

/-- Call with the original least-significant word at each position. This
permits an in-place traversal after saving that word. Index zero is least
significant and index eight denotes the top nine bits. -/
@[export regscript_p521_even_y_limb]
def evenLimb (low limb : UInt64) (index : UInt8) : UInt64 :=
  if low % 2 == 1 then limb ^^^ (if index == 8 then 0x1ff else 0xffffffffffffffff)
  else limb

/-- Subtracting a canonical coordinate from this Mersenne prime complements
exactly the low 521 bits, with no inter-limb borrow. -/
theorem complement_eq (y : Nat) (canonical : y < prime) : y ^^^ prime = prime - y := by
  have bound : y < 2^521 := Nat.lt_of_lt_of_le canonical (Nat.sub_le _ _)
  have complement := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 521 y))
  simpa only [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound, prime] using complement

theorem evenRepresentative_spec (y : Nat) (canonical : y < prime) :
    evenRepresentative y < prime ∧ evenRepresentative y % 2 = 0 := by
  unfold evenRepresentative prime at *
  split <;> omega

/-- Both choices have the same square modulo p, so changing parity preserves
the curve equation after a square root is found. -/
theorem evenRepresentative_square (y : Nat) (canonical : y < prime) :
    (evenRepresentative y)^2 % prime = y^2 % prime := by
  unfold evenRepresentative
  split
  · let u := prime - y
    have sum : u + y = prime := Nat.sub_add_cancel (Nat.le_of_lt canonical)
    have congruent : u*u + y*prime = y*y + u*prime := by
      rw [← sum, Nat.mul_add, Nat.mul_add, Nat.mul_comm y u]
      omega
    simpa [Nat.pow_succ, u] using congrArg (· % prime) congruent
  · rfl

private theorem digit_xor (y mask i : Nat) :
    digit (y ^^^ mask) i = digit y i ^^^ digit mask i := by
  apply UInt64.toNat_inj.mp
  simp only [digit, UInt64.toNat_ofNat', UInt64.toNat_xor, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

private theorem mask_digits : ∀ i : Fin 9,
    (if i.val.toUInt8 == 8 then (0x1ff : UInt64) else 0xffffffffffffffff) = digit prime i.val := by
  decide +kernel

/-- For each of the nine machine words, the scalar C entry point returns the
corresponding digit of the even representative for the entire canonical
coordinate, including zero and the p−1 boundary. -/
theorem evenLimb_eq (y : Nat) (canonical : y < prime) (i : Fin 9) :
    evenLimb (digit y 0) (digit y i.val) i.val.toUInt8 = digit (evenRepresentative y) i.val := by
  have lowParity : (digit y 0 % 2 == 1) = true ↔ y % 2 = 1 := by
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, digit, Nat.mul_zero, Nat.pow_zero,
      Nat.div_one, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  by_cases odd : y % 2 = 1
  · have test := lowParity.mpr odd
    rw [evenLimb, if_pos test, mask_digits, ← digit_xor, complement_eq y canonical,
      evenRepresentative, if_pos odd]
  · have test := fun h => odd (lowParity.mp h)
    rw [evenLimb, if_neg test, evenRepresentative, if_neg odd]

end RegScript.VM.CurveP521

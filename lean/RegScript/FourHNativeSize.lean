import RegScript.FourHNativeBits

set_option linter.unusedSimpArgs false

/-! Correspondence of the cheap 4h header preflight on backed caller spans.
The C interface additionally rejects a null input or result pointer. -/
namespace RegScript.FourHNative
open FourHWire (Cursor)

private structure Header where
  tag : Nat
  limit : Nat
  expansion : Nat
  low : Nat
  middle : Nat
  high : Nat
  mask : Nat

private def header : Header := ⟨4, 4000000, 16, 1, 2, 3, 63⟩

private def Header.nativeSize (h : Header) (bs : ByteArray) :=
  (bs[h.low]?.getD 0).toNat ||| (bs[h.middle]?.getD 0).toNat <<< 8 |||
    ((bs[h.high]?.getD 0).toNat &&& h.mask) <<< 16

private def Header.cpp (h : Header) :=
  "bool p2mr_4h_size(const uint8_t *item, size_t item_size, size_t physical_size, size_t *decoded_size) {\n    if (!decoded_size || !item || item_size < 4 || item_size > physical_size || physical_size > " ++ toString h.limit ++ " || item[0] != " ++ toString h.tag ++ ")\n        return false;\n    const size_t size = uint32_t(item[" ++ toString h.low ++ "]) | uint32_t(item[" ++ toString h.middle ++ "]) << 8 | uint32_t(item[" ++ toString h.high ++ "] & " ++ toString h.mask ++ ") << 16;\n    if (size > " ++ toString h.limit ++ " || size > " ++ toString h.expansion ++ " * physical_size)\n        return false;\n    *decoded_size = size;\n    return true;\n}"

set_option maxRecDepth 32768 in
theorem size_source : fourHCpp! "p2mr_4h_size" = header.cpp := by decide +kernel

private theorem u8high (b : UInt8) {i : Nat} (hi : 8 ≤ i) : b.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem header_peek (bs : ByteArray) :
    header.nativeSize bs = peek ⟨bs,8⟩ 22 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have mask : 63 = 2^6-1 := rfl
  simp only [Header.nativeSize, header, Nat.testBit_or, Nat.testBit_shiftLeft,
    mask, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 22
  · rw [peek_bit _ (by decide) h]
    by_cases a : i < 8
    · simp [show ¬i ≥ 8 by omega, show ¬i ≥ 16 by omega,
        show (8+i)/8 = 1 by omega, show (8+i)%8 = i by omega]
    · rw [u8high _ (by omega)]
      by_cases b : i < 16
      · simp [show i ≥ 8 by omega, show ¬i ≥ 16 by omega,
          show (8+i)/8 = 2 by omega, show (8+i)%8 = i-8 by omega]
      · simp [show i ≥ 16 by omega, u8high _ (show 8 ≤ i-8 by omega),
          show i-16 < 6 by omega, show (8+i)/8 = 3 by omega, show (8+i)%8 = i-16 by omega]
  · have p : peek ⟨bs,8⟩ 22 < 2^22 := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 22 ≤ i)))]
    simp [u8high _ (show 8 ≤ i by omega), u8high _ (show 8 ≤ i-8 by omega),
      show ¬i-16 < 6 by omega]

/-- C admission, on backed input, with a valid output-size pointer. -/
def nativeSize (bs : ByteArray) (physical : Nat) : Option Nat := do
  guard (4 ≤ bs.size ∧ bs.size ≤ physical ∧ physical ≤ header.limit ∧
    bs[0]? = some (UInt8.ofNat header.tag))
  let n := header.nativeSize bs
  guard (n ≤ header.limit ∧ n ≤ header.expansion * physical)
  return n

theorem nativeSize_eq (bs : ByteArray) (physical : Nat) :
    nativeSize bs physical = do
      let n ← FourHWire.declaredSize bs
      guard (bs.size ≤ physical ∧ physical ≤ 4000000 ∧ n ≤ min 4000000 (16*physical))
      return n := by
  unfold nativeSize
  rw [header_peek]
  by_cases tag : bs[0]? = some 4
  · by_cases backed : 4 ≤ bs.size
    · have fits : 8+22 ≤ bs.size*8 := by omega
      by_cases container : bs.size ≤ physical
      all_goals by_cases cap : physical ≤ 4000000
      all_goals simp [FourHWire.declaredSize, guard, tag, backed,
        bits_eq_peek _ (by decide : 22 ≤ 25), fits, header, Nat.le_min,
        container, cap, failure, Alternative.failure]
      first | rfl | split <;> simp_all
    · have fits : ¬8+22 ≤ bs.size*8 := by omega
      simp [FourHWire.declaredSize, guard, tag, backed, bits_eq_peek _ (by decide : 22 ≤ 25),
        fits, header]
  · simp [FourHWire.declaredSize, guard, tag, header, failure, Alternative.failure]

end RegScript.FourHNative

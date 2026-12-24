import RegScript.Wire

namespace RegScript.ReleaseDigitFields

structure Fields where
  source : UInt8
  count : Nat
  width : UInt8
  deriving DecidableEq

def decode (hi lo : UInt8) : Fields :=
  let word := hi.toNat * 256 + lo.toNat
  ⟨(word / 512).toUInt8, word / 8 % 64 + 1, (word % 8 + 1).toUInt8⟩

/-- The native reader extracts the split count directly from the two bytes. -/
theorem bytewise (hi lo : UInt8) :
    decode hi lo = ⟨(hi.toNat / 2).toUInt8,
      hi.toNat % 2 * 32 + lo.toNat / 8 + 1, (lo.toNat % 8 + 1).toUInt8⟩ := by
  have := lo.toNat_lt
  dsimp only [decode]
  congr 1
  · congr 1; omega
  · omega
  · congr 1; omega

theorem bounds (hi lo : UInt8) :
    (decode hi lo).source.toNat < 128 ∧
    1 ≤ (decode hi lo).count ∧ (decode hi lo).count ≤ 64 ∧
    1 ≤ (decode hi lo).width.toNat ∧ (decode hi lo).width.toNat ≤ 8 := by
  have := hi.toNat_lt
  have := lo.toNat_lt
  rw [bytewise]
  have src : (hi.toNat / 2).toUInt8.toNat = hi.toNat / 2 :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  have w : (lo.toNat % 8 + 1).toUInt8.toNat = lo.toNat % 8 + 1 :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  simp only [src,w]
  omega

theorem roundtrip (src width : UInt8) (count : Nat) (scalar : src.toNat < 128)
    (bits : 1 ≤ width.toNat ∧ width.toNat ≤ 8) (digits : 1 ≤ count ∧ count ≤ 64) :
    let word := src.toNat * 512 + (count - 1) * 8 + (width.toNat - 1)
    decode (word / 256).toUInt8 (word % 256).toUInt8 = ⟨src,count,width⟩ := by
  intro word
  have fit : word < 65536 := by unfold word; omega
  have hi : (word / 256).toUInt8.toNat = word / 256 :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  have lo : (word % 256).toUInt8.toNat = word % 256 :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  simp only [decode,hi,lo,show word / 256 * 256 + word % 256 = word by omega]
  unfold word
  congr 1
  · rw [show (src.toNat * 512 + (count - 1) * 8 + (width.toNat - 1)) / 512 = src.toNat by omega]
    exact UInt8.ofNat_toNat
  · omega
  · rw [show (src.toNat * 512 + (count - 1) * 8 + (width.toNat - 1)) % 8 + 1 = width.toNat by omega]
    exact UInt8.ofNat_toNat

end RegScript.ReleaseDigitFields

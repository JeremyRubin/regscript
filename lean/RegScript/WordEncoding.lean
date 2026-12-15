import Init

namespace RegScript.WordEncoding

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- Read a big-endian magnitude, using the same shift and OR as the word reader. -/
def readBE (bytes : List Byte) : Word :=
  bytes.foldl (fun acc byte => (acc <<< (8#64)) ||| byte.zeroExtend 64) 0

/-- Emit the low bytes of a word, least significant byte first. -/
def bytesLE : Nat → Word → List Byte
  | 0, _ => []
  | n + 1, x => x.truncate 8 :: bytesLE n ((x.extractLsb' 8 56).zeroExtend 64)

def readLE (bytes : List Byte) : Word := readBE bytes.reverse

def registerBytes (x : Word) := (bytesLE 8 x).reverse

private theorem appendByte (x : Word) (b : Byte) :
    ((x <<< (8#64)) ||| b.zeroExtend 64).toNat = (x.toNat * 256 + b.toNat) % 2 ^ 64 := by
  have low : b.toNat < 2 ^ 8 := b.isLt
  have small : b.toNat < 2 ^ 64 := by omega
  have packed := congrArg (fun n => n % 2 ^ 64) (Nat.shiftLeft_add_eq_or_of_lt low x.toNat)
  simp only [Nat.or_mod_two_pow,Nat.mod_eq_of_lt small,Nat.shiftLeft_eq] at packed
  simp only [BitVec.toNat_or,BitVec.shiftLeft_eq',BitVec.toNat_shiftLeft,BitVec.toNat_setWidth]
  simpa [Nat.shiftLeft_eq,Nat.mod_eq_of_lt small] using packed.symm

private theorem read_cons (b : Byte) (bs : List Byte) :
    (readLE (b::bs)).toNat = ((readLE bs).toNat * 256 + b.toNat) % 2 ^ 64 := by
  simpa [readLE,readBE,List.foldl_append] using appendByte (readLE bs) b

private theorem byteRoundtrip (n : Nat) (x : Word) (fits : x.toNat < 256 ^ n) :
    readLE (bytesLE n x) = x := by
  induction n generalizing x with
  | zero =>
    apply BitVec.toNat_inj.mp
    change 0 = x.toNat
    simp at fits; exact fits.symm
  | succ n ih =>
    let high := (x.extractLsb' 8 56).zeroExtend 64
    have word := x.isLt
    have quotient : high.toNat = x.toNat / 256 := by
      simp only [high,BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
      omega
    have room : high.toNat < 256 ^ n := by
      rw [quotient]; rw [Nat.pow_succ] at fits; omega
    apply BitVec.toNat_inj.mp
    change (readLE (x.truncate 8 :: bytesLE n high)).toNat = _
    rw [read_cons,ih high room,quotient]
    change (x.toNat / 256 * 256 + x.toNat % 256) % 2 ^ 64 = x.toNat
    omega

/-- All 64 bits, including the sign bit, survive a register write and read. -/
theorem register_roundtrip (x : Word) : readBE (registerBytes x) = x :=
  byteRoundtrip 8 x x.isLt

/-- LOAD32 reads exactly four witness bytes and zero-extends the unsigned value. -/
theorem load32 (a b c d : Byte) :
    readLE [a, b, c, d] = (d ++ c ++ b ++ a).zeroExtend 64 := by
  have concat {n : Nat} (w : BitVec n) (byte : Byte) :
      (w ++ byte).toNat = w.toNat * 256 + byte.toNat := by
    change (w.toNat <<< 8 ||| byte.toNat) = _
    simpa [Nat.shiftLeft_eq] using (Nat.shiftLeft_add_eq_or_of_lt byte.isLt w.toNat).symm
  apply BitVec.toNat_inj.mp
  simp only [read_cons,BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),concat]
  rw [show (readLE []).toNat = 0 from rfl]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  omega

/-- The CompactSize encoder selects the shortest permitted payload width. -/
def packCompact (x : Word) : List Byte :=
  if x < 253 then [x.truncate 8]
  else if x ≤ 0xffff then 253 :: bytesLE 2 x
  else if x ≤ 0xffffffff then 254 :: bytesLE 4 x
  else 255 :: bytesLE 8 x

/-- Parse a single canonical CompactSize integer, requiring the exact width
selected by its marker. A VM stream parser leaves subsequent fields unread. -/
def unpackCompact : List Byte → Option Word
  | [a] => if a < 253 then some (a.zeroExtend 64) else none
  | [253, a, b] => let x := readLE [a, b]; if x ≥ 253 then some x else none
  | [254, a, b, c, d] =>
      let x := readLE [a, b, c, d]; if x > 0xffff then some x else none
  | [255, a, b, c, d, e, f, g, h] =>
      let x := readLE [a, b, c, d, e, f, g, h]; if x > 0xffffffff then some x else none
  | _ => none

/-- PACKCOMPACT followed by LOADCOMPACT recovers every unsigned 64-bit word. -/
theorem compact_roundtrip (x : Word) : unpackCompact (packCompact x) = some x := by
  unfold packCompact
  split
  · rename_i tiny
    have room : x.toNat < 253 := tiny
    have id : (x.truncate 8).zeroExtend 64 = x := by
      apply BitVec.toNat_inj.mp
      simp only [BitVec.toNat_setWidth]
      omega
    have tag : x.truncate 8 < 253 := by change x.toNat % 256 < 253; omega
    change (if x.truncate 8 < 253 then some ((x.truncate 8).zeroExtend 64) else none) = _
    rw [if_pos tag,id]
  · rename_i large
    split
    · rename_i short
      have room : x.toNat ≤ 65535 := short
      change (if readLE (bytesLE 2 x) ≥ 253 then some (readLE (bytesLE 2 x)) else none) = _
      rw [byteRoundtrip 2 x (by omega),if_pos (BitVec.not_lt.mp large)]
    · rename_i more
      split
      · rename_i medium
        have room : x.toNat ≤ 4294967295 := medium
        change (if readLE (bytesLE 4 x) > 0xffff then some (readLE (bytesLE 4 x)) else none) = _
        rw [byteRoundtrip 4 x (by omega),if_pos (BitVec.not_le.mp more)]
      · rename_i longest
        change (if readLE (bytesLE 8 x) > 0xffffffff then some (readLE (bytesLE 8 x)) else none) = _
        rw [byteRoundtrip 8 x x.isLt,if_pos (BitVec.not_le.mp longest)]

end RegScript.WordEncoding

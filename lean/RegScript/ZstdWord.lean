import RegScript.WordBits
import RegScript.ZstdBits

/-! The little-endian word implementation and the byte/bit specification
agree for every field. The reverse reader may consume several consecutive
fields from a single left-aligned 64-bit word, including on short input. -/
namespace RegScript.Zstd

theorem bitRead_add (input : ByteArray) (off a b : Nat) :
    bitRead input off (a + b) =
      bitRead input off a + 2^a * bitRead input (off + a) b := by
  induction a generalizing off with
  | zero => simp [bitRead]
  | succ a ih =>
    rw [Nat.succ_add, bitRead, bitRead, ih, Nat.pow_succ]
    rw [show off + 1 + a = off + (a + 1) by omega]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.mul_left_comm]

theorem bitRead_bound (input : ByteArray) (off w : Nat) : bitRead input off w < 2^w := by
  induction w generalizing off with
  | zero => simp [bitRead]
  | succ w ih =>
    rw [bitRead, Nat.pow_succ]
    have := ih (off + 1)
    omega

private theorem byte_eq (input : ByteArray) (i : Nat) :
    bitRead input (8 * i) 8 = byteAt input i := by
  have bound : byteAt input i < 256 := UInt8.toNat_lt _
  simp [bitRead, Nat.shiftRight_eq_div_pow, Nat.add_assoc,
    Nat.mul_add_div (by decide : 0 < 8)]
  omega

theorem little_eq (input : ByteArray) (i n : Nat) :
    little input i n = bitRead input (8*i) (8*n) := by
  induction n generalizing i with
  | zero => simp [little, bitRead]
  | succ n ih =>
    rw [little, Nat.mul_succ, Nat.add_comm (8*n), bitRead_add, byte_eq, ih, Nat.mul_succ]

private theorem extract_bits (input : ByteArray) (off n skip w : Nat)
    (room : skip + w ≤ n) :
    bitRead input off n / 2^skip % 2^w = bitRead input (off + skip) w := by
  rw [show n = skip + (w + (n - (skip + w))) by omega, bitRead_add,
    Nat.add_mul_div_left _ _ (by exact Nat.two_pow_pos _),
    Nat.div_eq_of_lt (bitRead_bound ..), Nat.zero_add, bitRead_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitRead_bound ..)]

def wordRead (input : ByteArray) (off w : Nat) : Nat :=
  little input (off / 8) ((off % 8 + w + 7) / 8) >>> (off % 8) % 2^w

theorem wordRead_eq : wordRead = bitRead := by
  funext input off w
  unfold wordRead
  rw [Nat.shiftRight_eq_div_pow, little_eq, extract_bits _ _ _ _ _ (by omega),
    show 8 * (off / 8) + off % 8 = off by omega]

open RestrictedC

private theorem little_join (input : ByteArray) (off n m : Nat) :
    little input off (n + m) =
      little input off n ||| (little input (off + n) m <<< (8*n)) := by
  rw [little_eq, Nat.mul_add, bitRead_add, little_eq, little_eq, Nat.mul_add,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (bitRead_bound ..), Nat.shiftLeft_eq,
    Nat.add_comm, Nat.mul_comm]

private theorem short_eq (input : ByteArray) (n : Nat) (room : n ≤ 8) :
    lookProgram.short (byteAt input) n = little input 0 n <<< (8 * (8 - n)) := by
  induction n with
  | zero => simp [LookProgram.short, little]
  | succ n ih =>
    rw [LookProgram.short, ih (by omega), little_join,
      show little input (0+n) 1 = byteAt input n by simp [little],
      Nat.shiftLeft_or_distrib]
    change (little input 0 n <<< (8 * (8 - n)) >>> 8 ||| byteAt input n <<< 56) = _
    rw [show 8 * (8 - n) = 8 * (8 - (n+1)) + 8 by omega, Nat.shiftLeft_add,
      Nat.shiftLeft_shiftRight, ← Nat.shiftLeft_add, show 8*n + 8*(8-(n+1)) = 56 by omega]

private theorem padding_eq (left : Nat) :
    lookProgram.padding left = 8 * ((left + 7) / 8) - left := by
  change ((2^32 - left % 2^32) % 2^32) &&& 7 = _
  rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The long branch touches exactly eight backed bytes. The short
loop touches positions strictly below n. Only the unsigned negation and
the final shift deliberately discard high bits. -/
theorem look_bounds {size left : Nat} (backed : left ≤ 8 * size) (fits : left + 7 < 2^32) :
    let n := lookProgram.count left
    n ≤ size ∧ n < 2^32 ∧ lookProgram.padding left < 8 ∧
      (n ≥ lookProgram.bytes → n - lookProgram.bytes + lookProgram.half + 4 ≤ size) := by
  rw [padding_eq]
  simp only [LookProgram.count, LookProgram.mask, LookProgram.half, lookProgram]
  omega

/-- The two 32-bit loads use the little-endian read contract. The
byte-at-a-time loop on a short input leaves padding at the low end. -/
def look (input : ByteArray) := lookProgram.eval (byteAt input) (fun i => little input i 4)

theorem look_eq (input : ByteArray) (left : Nat) :
    look input left =
    let n := (left + 7) / 8
    let first := n - 8
    let pad := 8 * (8 - (n - first)) + (8*n - left)
    (little input first (n - first) <<< pad) % 2^64 := by
  unfold look LookProgram.eval
  rw [padding_eq]
  dsimp only
  let n := (left + 7) / 8
  change ((if n ≥ 8 then little input (n-8) 4 ||| (little input (n-8+4) 4 <<< (8*4))
    else lookProgram.short (byteAt input) n) <<< (8*n-left)) % 2^64 =
      (little input (n-8) (n-(n-8)) <<< (8*(8-(n-(n-8))) + (8*n-left))) % 2^64
  split
  · rw [← little_join, show n - (n-8) = 8 by omega, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  · rw [short_eq input n (by omega), show n-8 = 0 by omega, Nat.sub_zero, Nat.shiftLeft_add]

def lookField (word used width : Nat) :=
  (fieldProgram.eval ((word <<< used) % 2^64) width).1

theorem field_bounds {word width : Nat} (fits : word < 2^64) (small : width ≤ 32) :
    fieldProgram.splitAt < 64 ∧ width ≤ fieldProgram.rest ∧ fieldProgram.rest - width < 64 ∧
      width < 64 ∧ (fieldProgram.eval word width).1 < 2^32 ∧
      (fieldProgram.eval word width).2 < 2^64 := by
  refine ⟨by decide, ?_, ?_, by omega, ?_, Nat.mod_lt _ (by decide)⟩
  · change width ≤ 63; omega
  · change 63 - width < 64; omega
  · change (word >>> 1) >>> (63-width) < 2^32
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_lt_iff_lt_mul (by exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)),
      ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega))

private theorem high_bits (x pad used w : Nat) (room : pad + used + w ≤ 64) (hw : w ≤ 63) :
    lookField ((x <<< pad) % 2^64) used w = x / 2^(64 - w - (pad + used)) % 2^w := by
  unfold lookField
  simp only [FieldProgram.eval, FieldProgram.rest, fieldProgram]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, show 1 + (63-w) = 64-w by omega]
  have p : 2^64 = 2^(64-w) * 2^w := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [p, Nat.mod_mul_right_div_self]
  have q : 2^(64-w) = 2^(64-w-(pad+used)) * 2^(pad+used) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [q, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

/-- The 57-bit refill rule works for every grouping of fields, even
when the first load is short or one of the fields has width zero. -/
theorem lookField_eq (input : ByteArray) (left used width : Nat)
    (fits : used + width ≤ 57) (valid : used + width ≤ left) :
    lookField (look input left) used width = bitRead input (left - used - width) width := by
  rw [look_eq]
  dsimp only
  rw [high_bits _ _ _ _ (by omega) (by omega), little_eq,
    extract_bits _ _ _ _ _ (by omega)]
  congr 1
  omega

/-- A Huffman lookup peeks at the full prefix even if the last code has
fewer bits than the table depth. The unused low bits are then zero. -/
theorem lookField_padded (input : ByteArray) (left used width : Nat)
    (fits : used + width ≤ 57) (valid : used ≤ left) :
    let avail := min width (left - used)
    lookField (look input left) used width =
      bitRead input (left - used - avail) avail * 2 ^ (width - avail) := by
  by_cases full : used + width ≤ left
  · simp [Nat.min_eq_left (show width ≤ left - used by omega),
      lookField_eq input left used width fits full]
  simp only [Nat.min_eq_right (show left - used ≤ width by omega), Nat.sub_self]
  let n := (left + 7) / 8
  have short : n - 8 = 0 := by unfold n; omega
  have pad : 8 * (8 - n) + (8 * n - left) + used = 64 - (left - used) := by
    unfold n; omega
  have whole : 2^64 = 2^(left - used) * 2^(64 - (left - used)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have bits : little input 0 n % 2^(left - used) = bitRead input 0 (left - used) := by
    rw [little_eq, show 8*n = (left - used) + (8*n - (left - used)) by unfold n; omega,
      bitRead_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitRead_bound ..)]
  have gap : 2^(64 - (left - used)) = 2^(width - (left - used)) * 2^(64 - width) := by
    rw [← Nat.pow_add, show width - (left - used) + (64 - width) = 64 - (left - used) by omega]
  rw [look_eq]
  unfold lookField
  simp only [FieldProgram.eval, FieldProgram.rest, fieldProgram]
  rw [short, Nat.sub_zero, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_assoc,
    ← Nat.pow_add, pad, whole, Nat.mul_mod_mul_right, bits, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 1 + (63 - width) = 64 - width by omega, gap, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end RegScript.Zstd

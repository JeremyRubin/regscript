import RegScript.SLHFields
import RegScript.SLHSpec

namespace RegScript.SLH128s
open VM

private theorem bits_between (a b c : Bytes) :
    bits (a ++ b ++ c) (a.length * 8) (b.length * 8) = unsigned b := by
  unfold bits
  rw [List.length_append, List.length_append]
  have shift : (a.length + b.length + c.length) * 8 - (a.length * 8 + b.length * 8) =
    c.length * 8 := by omega
  rw [shift, Nat.shiftRight_eq_div_pow, Nat.mul_comm c.length 8, Nat.pow_mul,
    Nat.mul_comm b.length 8, Nat.pow_mul, unsigned_append, unsigned_append]
  change ((_ * _ + unsigned b) * 256 ^ c.length + unsigned c) / 256 ^ c.length % 256 ^ b.length = _
  have cp : 0 < 256 ^ c.length := Nat.pow_pos (by decide)
  simp [Nat.mul_comm _ (256 ^ c.length), Nat.mul_add_div cp, Nat.div_eq_of_lt (unsigned_lt c),
    Nat.add_mod, Nat.mod_eq_of_lt (unsigned_lt b)]

/-- A byte-aligned, in-range SLICE reads the same big-endian integer as the
corresponding substring of the input. -/
theorem bits_slice (xs : Bytes) (start count : Nat) (fits : start + count ≤ xs.length) :
    bits xs (start * 8) (count * 8) = unsigned ((xs.drop start).take count) := by
  let a := xs.take start
  let b := (xs.drop start).take count
  let c := (xs.drop start).drop count
  have alen : a.length = start := by simp [a]; omega
  have blen : b.length = count := by simp [b]; omega
  have eq : a ++ b ++ c = xs := by simp only [a, b, c, List.append_assoc, List.take_append_drop]
  simpa only [eq, alen, blen] using bits_between a b c

end RegScript.SLH128s

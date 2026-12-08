import RegScript.Common

namespace RegScript.VM

@[simp] theorem bigEndian_length (n width : Nat) : (bigEndian n width).length = width := by
  simp [bigEndian]

private theorem unsigned_acc (bs : Bytes) (a : Nat) :
    bs.foldl (fun n b => n * 256 + b.toNat) a = a * 256 ^ bs.length + unsigned bs := by
  induction bs generalizing a with
  | nil => simp [unsigned]
  | cons b bs ih =>
    change bs.foldl _ (a * 256 + b.toNat) = _ + bs.foldl _ (0 * 256 + b.toNat)
    rw [ih, ih]
    simp only [Nat.zero_mul, Nat.zero_add, List.length_cons, Nat.pow_succ, Nat.add_mul]
    ac_rfl

theorem unsigned_append (a b : Bytes) :
    unsigned (a ++ b) = unsigned a * 256 ^ b.length + unsigned b := by
  unfold unsigned
  rw [List.foldl_append, unsigned_acc]
  rfl

theorem unsigned_bigEndian_mod (n width : Nat) : unsigned (bigEndian n width) = n % 256 ^ width := by
  induction width with
  | zero => change 0 = n % 1; omega
  | succ k ih =>
    have next : bigEndian n (k+1) = (UInt8.ofNat (n >>> (8*k))) :: bigEndian n k := by
      simp [bigEndian, List.range_succ]
    rw [next]
    change (bigEndian n k).foldl _ (0 * 256 + (UInt8.ofNat (n >>> (8*k))).toNat) = _
    rw [unsigned_acc, bigEndian_length, ih, Nat.mod_pow_succ]
    have power : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
    rw [Nat.shiftRight_eq_div_pow, power]
    change (0 * 256 + ((n / 256 ^ k) % 256)) * 256 ^ k + n % 256 ^ k = _
    simp only [Nat.zero_mul, Nat.zero_add]
    ac_rfl

theorem unsigned_bigEndian (n width : Nat) (h : n < 256 ^ width) :
    unsigned (bigEndian n width) = n := by rw [unsigned_bigEndian_mod, Nat.mod_eq_of_lt h]

theorem unsigned_cons (x : UInt8) (xs : Bytes) :
    unsigned (x :: xs) = x.toNat * 256 ^ xs.length + unsigned xs := by
  change xs.foldl _ (0 * 256 + x.toNat) = _
  rw [unsigned_acc, Nat.zero_mul, Nat.zero_add]

theorem unsigned_lt (xs : Bytes) : unsigned xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [unsigned_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ xs.length)]
    calc
      _ < x.toNat * 256 ^ xs.length + 256 ^ xs.length := Nat.add_lt_add_left ih _
      _ = (x.toNat + 1) * 256 ^ xs.length := (Nat.succ_mul ..).symm
      _ ≤ 256 * 256 ^ xs.length := Nat.mul_le_mul_right _ x.toNat_lt

private theorem unsigned_injective (a b : Bytes) (hlen : a.length = b.length)
    (eq : unsigned a = unsigned b) : a = b := by
  induction a generalizing b with
  | nil => simpa using hlen.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp at hlen
      rw [unsigned_cons, unsigned_cons, ← hlen] at eq
      have loY := unsigned_lt ys
      rw [← hlen] at loY
      have high := congrArg (· / 256 ^ xs.length) eq
      have pos : 0 < 256 ^ xs.length := Nat.pow_pos (by decide)
      simp only [Nat.mul_comm _ (256 ^ xs.length), Nat.mul_add_div pos,
        Nat.div_eq_of_lt (unsigned_lt xs), Nat.div_eq_of_lt loY, Nat.add_zero] at high
      have xy := UInt8.toNat_inj.mp high
      subst y
      congr 1
      exact ih ys hlen (Nat.add_left_cancel eq)

@[simp] theorem bigEndian_unsigned (xs : Bytes) : bigEndian (unsigned xs) xs.length = xs := by
  apply unsigned_injective _ _ (bigEndian_length ..)
  exact unsigned_bigEndian _ _ (unsigned_lt _)

end RegScript.VM

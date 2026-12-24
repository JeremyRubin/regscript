import RegScript.Execute

namespace RegScript.VM.CPolicyArithmetic
open PolicyNumber

local notation "limb" => (4294967296 : Nat)
local notation "modulus" => (18446744073709551616 : Nat)

@[export regscript_policy_product_high]
def highWord (x y : UInt64) : UInt64 :=
  let al := x.toUInt32.toUInt64
  let ah := x / 4294967296
  let bl := y.toUInt32.toUInt64
  let bh := y / 4294967296
  let mid := ah * bl + al * bl / 4294967296
  ah * bh + mid / 4294967296 + (al * bh + mid.toUInt32.toUInt64) / 4294967296

private theorem mul_limb_bound {a b : Nat} (ha : a < limb) (hb : b < limb) :
    a * b ≤ 18446744065119617025 :=
  Nat.mul_le_mul (show a ≤ 4294967295 by omega) (show b ≤ 4294967295 by omega)

/-- Two unsigned 32-bit limbs give the high half of the unsigned product.
The quotients are carries, including the carry out of the low-low product. -/
theorem highWord_correct (x y : UInt64) : (highWord x y).toNat = x.toNat * y.toNat / modulus := by
  let al := x.toNat % limb
  let ah := x.toNat / limb
  let bl := y.toNat % limb
  let bh := y.toNat / limb
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have al_lt : al < limb := Nat.mod_lt _ (by decide)
  have bl_lt : bl < limb := Nat.mod_lt _ (by decide)
  have ah_lt : ah < limb := by dsimp [ah]; omega
  have bh_lt : bh < limb := by dsimp [bh]; omega
  have ll := mul_limb_bound al_lt bl_lt
  have lh := mul_limb_bound al_lt bh_lt
  have hl := mul_limb_bound ah_lt bl_lt
  have hh := mul_limb_bound ah_lt bh_lt
  let middle := ah * bl + al * bl / limb
  have midBound : middle < modulus := by dsimp [middle]; omega
  have secondBound : al * bh + middle % limb < modulus := by omega
  have lastBound : ah * bh + middle / limb + (al * bh + middle % limb) / limb < modulus := by omega
  have alg : x.toNat * y.toNat =
      al * bl + limb * (ah * bl + al * bh) + modulus * (ah * bh) := by
    have X : x.toNat = al + limb * ah := (Nat.mod_add_div _ _).symm
    have Y : y.toNat = bl + limb * bh := (Nat.mod_add_div _ _).symm
    rw [X,Y]
    grind only
  have spec : ah * bh + middle / limb + (al * bh + middle % limb) / limb =
      x.toNat * y.toNat / modulus := by dsimp [middle]; omega
  rw [← spec]
  simp only [highWord, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  change ((((ah * bh) % modulus + ((ah * bl % modulus + al * bl % modulus / limb) % modulus) / limb) % modulus +
    ((al * bh % modulus + ((ah * bl % modulus + al * bl % modulus / limb) % modulus) % limb) % modulus) / limb) % modulus) = _
  rw [Nat.mod_eq_of_lt (show ah * bh < modulus by omega),
      Nat.mod_eq_of_lt (show ah * bl < modulus by omega),
      Nat.mod_eq_of_lt (show al * bl < modulus by omega),
      Nat.mod_eq_of_lt (show al * bh < modulus by omega)]
  change ((ah * bh + middle % modulus / limb) % modulus +
    ((al * bh + middle % modulus % limb) % modulus) / limb) % modulus = _
  simp only [Nat.mod_eq_of_lt midBound, Nat.mod_eq_of_lt secondBound,
    Nat.mod_eq_of_lt (show ah * bh + middle / limb < modulus by omega), Nat.mod_eq_of_lt lastBound]

/-- The low word wraps exactly when it falls below the addend. -/
def addWord (p : UInt64 × UInt64) (v : UInt64) : UInt64 × UInt64 :=
  let low := p.1 + v
  (low, p.2 + (if low < v then 1 else 0))

def wide (p : UInt64 × UInt64) : Nat := p.1.toNat + modulus * p.2.toNat

theorem addWord_correct (p : UInt64 × UInt64) (v : UInt64)
    (fits : wide p + v.toNat < modulus * modulus) :
    wide (addWord p v) = wide p + v.toNat := by
  have hlo := p.1.toNat_lt
  have hhi := p.2.toNat_lt
  have hv := v.toNat_lt
  unfold wide at *
  dsimp only [addWord]
  split <;> simp [UInt64.toNat_add, UInt64.lt_iff_toNat_lt] at * <;> omega

/-- The largest MULADD result is exactly 2^128 - 1. -/
theorem mulAdd_correct (a b c d : UInt64) :
    wide (addWord (addWord (a * b, highWord a b) c) d) =
      a.toNat * b.toNat + c.toNat + d.toNat := by
  let hi := highWord a b
  have high : hi.toNat = a.toNat * b.toNat / modulus := highWord_correct a b
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have bound := Nat.mul_le_mul (show a.toNat ≤ 18446744073709551615 by omega)
    (show b.toNat ≤ 18446744073709551615 by omega)
  have prod : wide (a * b, hi) = a.toNat * b.toNat := by
    simp only [wide, UInt64.toNat_mul, high]
    exact Nat.mod_add_div _ _
  have first := addWord_correct (a * b, hi) c (by omega)
  change wide (addWord (addWord (a * b, hi) c) d) = _
  rw [addWord_correct _ d (by omega), first, prod]

def signed (w : UInt64) : Int :=
  if w.toNat < 2^63 then w.toNat else (w.toNat : Int) - 2^64

theorem word_signed (w : UInt64) : unsignedWord (signed w) = w.toNat := by
  have h := w.toNat_lt
  simp only [signed, unsignedWord]
  split <;> omega

theorem signed_toInt (w : UInt64) : w.toInt64.toInt = signed w := by
  change w.toBitVec.toInt = signed w
  rw [BitVec.toInt_eq_toNat_cond]
  change (if 2 * w.toNat < 2^64 then (w.toNat : Int) else w.toNat - 2^64) = _
  unfold signed
  split <;> split <;> omega

@[export regscript_policy_arithmetic_low]
def lowWord (kind : UInt8) (x y : UInt64) : UInt64 :=
  match kind with
  | 4 => x + y | 5 => x - y | 6 => if x = y then 1 else 0
  | 7 => if x.toInt64 < y.toInt64 then 1 else 0 | _ => x * y

private theorem encode_congr {a b : Int} (h : unsignedWord a = unsignedWord b) :
    encodeWord a = encodeWord b := by simp only [encodeWord, h]

private theorem unsigned_nat (v : Nat) : unsignedWord (Int.ofNat v) = v % modulus := by
  rfl

theorem add_eq (x y : UInt64) : encodeWord (signed x + signed y) =
    encodeWord (Int.ofNat (lowWord 4 x y).toNat) := by
  apply encode_congr
  rw [unsigned_nat]
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [lowWord, UInt64.toNat_add, unsignedWord, signed]
  split <;> split <;> omega

theorem sub_eq (x y : UInt64) : encodeWord (signed x - signed y) =
    encodeWord (Int.ofNat (lowWord 5 x y).toNat) := by
  apply encode_congr
  rw [unsigned_nat]
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [lowWord, UInt64.toNat_sub, unsignedWord, signed]
  split <;> split <;> omega

theorem eq_eq (x y : UInt64) : boolValue (signed x == signed y) =
    encodeWord (Int.ofNat (lowWord 6 x y).toNat) := by
  by_cases h : x = y
  · subst y
    simp [lowWord]
    decide +kernel
  · have h' : signed x ≠ signed y := by
      intro e
      apply h
      apply UInt64.toNat.inj
      simpa only [word_signed] using congrArg unsignedWord e
    have e : (signed x == signed y) = false := beq_eq_false_iff_ne.mpr h'
    simp [lowWord, h, e]
    decide +kernel

theorem lt_eq (x y : UInt64) : boolValue (signed x < signed y) =
    encodeWord (Int.ofNat (lowWord 7 x y).toNat) := by
  rw [← signed_toInt, ← signed_toInt]
  by_cases h : x.toInt64.toInt < y.toInt64.toInt <;>
    simp [lowWord, Int64.lt_iff_toInt_lt, h] <;> decide +kernel

theorem arithmetic_policy (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (kind a b : UInt8)
    (st : Machine) (left right : Bytes) (x y : UInt64)
    (first : st.source frame.ordinals.head? a = some left)
    (second : st.source frame.ordinals.head? b = some right)
    (dx : int64 left = some (signed x)) (dy : int64 right = some (signed y))
    (op : kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7) :
    policy ctx frame offset dst [kind,a,b] st =
      st.write dst (encodeWord (Int.ofNat (lowWord kind x y).toNat)) := by
  rcases op with rfl | rfl | rfl | rfl <;>
    simp [policy, first, second, dx, dy, add_eq, sub_eq, eq_eq, lt_eq]

theorem mul_policy (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (high a b : UInt8)
    (st : Machine) (left right : Bytes) (x y : UInt64)
    (first : st.source frame.ordinals.head? a = some left)
    (second : st.source frame.ordinals.head? b = some right)
    (dx : int64 left = some (signed x)) (dy : int64 right = some (signed y)) :
    policy ctx frame offset dst [0x20,high,a,b] st = (do
      let paid ← st.debit 1
      let mid ← paid.write high.toNat (encodeWord (Int.ofNat (highWord x y).toNat))
      mid.write dst (encodeWord (Int.ofNat (lowWord 0x20 x y).toNat))) := by
  have low : encodeWord (Int.ofNat (x.toNat * y.toNat)) =
      encodeWord (Int.ofNat (lowWord 0x20 x y).toNat) := by
    apply encode_congr
    rw [unsigned_nat, unsigned_nat]
    simp [lowWord, UInt64.toNat_mul]
  rw [← low]
  simp [policy, first, second, dx, dy, word_signed, highWord_correct]

end RegScript.VM.CPolicyArithmetic

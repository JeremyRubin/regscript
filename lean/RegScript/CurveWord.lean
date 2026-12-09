import RegScript.Policy
import RegScript.SLHFields

namespace RegScript.VM.CurveWord

/-- The maximum numerator is (2^32-1)^2 + (2^32-1), which fits in UInt64.
Reducing before narrowing permits another multiplication on the residue. -/
@[inline] private def mulAddMod (p x y z : UInt32) : UInt32 :=
  ((x.toUInt64 * y.toUInt64 + z.toUInt64) % p.toUInt64).toUInt32

/-- A zero modulus is rejected. Coordinates need not already be reduced. -/
@[export regscript_word_on_curve]
def onCurve (p a b x y : UInt32) : Bool :=
  if p == 0 then false else
    ((y.toUInt64 * y.toUInt64) % p.toUInt64).toUInt32 == mulAddMod p (mulAddMod p x x a) x b

private theorem mulAddMod_eq (p x y z : UInt32) (positive : 0 < p.toNat) :
    (mulAddMod p x y z).toNat = (x.toNat * y.toNat + z.toNat) % p.toNat := by
  have small (i : UInt32) : i.toNat ≤ 4294967295 := by have := i.toNat_lt; omega
  have product := Nat.mul_le_mul (small x) (small y)
  have plus := small z
  have prod64 : x.toNat * y.toNat < 2^64 := by omega
  have sum64 : x.toNat * y.toNat + z.toNat < 2^64 := by omega
  have reduced : (x.toNat * y.toNat + z.toNat) % p.toNat < 2^32 :=
    Nat.lt_trans (Nat.mod_lt _ positive) p.toNat_lt
  simp [mulAddMod, UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_add,
    UInt64.toNat_mul, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt prod64,
    Nat.mod_eq_of_lt sum64, Nat.mod_eq_of_lt reduced]

/-- Exact over every nonzero UInt32 modulus, including composite moduli. -/
theorem onCurve_iff (p a b x y : UInt32) :
    onCurve p a b x y = true ↔ 0 < p.toNat ∧
      y.toNat^2 % p.toNat = (x.toNat^3 + a.toNat*x.toNat + b.toNat) % p.toNat := by
  by_cases zero : p = 0
  · simp [onCurve, zero]
  · have positive : 0 < p.toNat := by
      have ne : p.toNat ≠ 0 := fun h => zero (UInt32.toNat_inj.mp h)
      omega
    simp only [onCurve, beq_iff_eq, zero, ↓reduceIte, positive, true_and]
    have square : ((y.toUInt64 * y.toUInt64) % p.toUInt64).toUInt32 = mulAddMod p y y 0 := by
      simp [mulAddMod]
    rw [square, ← UInt32.toNat_inj, mulAddMod_eq _ _ _ _ positive, mulAddMod_eq _ _ _ _ positive,
      mulAddMod_eq _ _ _ _ positive]
    simp only [UInt32.reduceToNat, Nat.add_zero, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_mod ((x.toNat*x.toNat+a.toNat)%p.toNat*x.toNat), Nat.mod_mul_mod,
      ← Nat.add_mod, Nat.add_mul]

/-- A nonzero leading modulus byte fixes the exact field width. Values below
p fit automatically; n has an independent encoding bound. -/
@[inline] private def encoded (width : UInt8) (p n : UInt32) : Bool :=
  if width == 1 then 1 ≤ p && p < 256 && n < 256
  else if width == 2 then 256 ≤ p && p < 65536 && n < 65536
  else if width == 3 then 65536 ≤ p && p < 16777216 && n < 16777216
  else width == 4 && 16777216 ≤ p

@[export regscript_word_valid_domain]
def validDomain (width : UInt8) (p a b x y n : UInt32) : Bool :=
  encoded width p n && p ≥ 5 && p % 2 == 1 && n ≥ 2 &&
    a < p && b < p && x < p && y < p && onCurve p a b x y

private theorem encoded_iff (w : UInt8) (p n : UInt32) (pos : 0 < w.toNat) (max : w.toNat ≤ 4) :
    encoded w p n = true ↔ 256^(w.toNat-1) ≤ p.toNat ∧
      p.toNat < 256^w.toNat ∧ n.toNat < 256^w.toNat := by
  have cases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  rcases cases with h|h|h|h <;> subst w <;>
    simp [encoded, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, p.toNat_lt, n.toNat_lt, and_assoc]

/-- Decode the same fixed-width big-endian slice used by VM.validDomain. -/
noncomputable def fieldWord (w : Nat) (fields : Bytes) (i : Nat) : UInt32 :=
  UInt32.ofNat (unsigned ((fields.drop (i*w)).take w))

private theorem field_fits (w : Nat) (fields : Bytes) (i : Nat) :
    unsigned ((fields.drop (i*w)).take w) < 256^w :=
  Nat.lt_of_lt_of_le (unsigned_lt _) (Nat.pow_le_pow_right (by decide)
    (by simp only [List.length_take]; exact Nat.min_le_left _ _ : ((fields.drop (i*w)).take w).length ≤ w))

private theorem fieldWord_eq (w : Nat) (fields : Bytes) (i : Nat) (small : w ≤ 4) :
    (fieldWord w fields i).toNat = unsigned ((fields.drop (i*w)).take w) :=
  UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (field_fits w fields i)
    (Nat.pow_le_pow_right (by decide) small : 256^w ≤ 256^4))

private theorem leading_byte (w : Nat) (fields : Bytes) (pos : 0 < w) (enough : w ≤ fields.length) :
    256^(w-1) ≤ unsigned (fields.take w) ↔ fields.head? ≠ some 0 := by
  cases w with
  | zero => omega
  | succ k =>
    cases fields with
    | nil => simp at enough
    | cons first rest =>
      have room : k ≤ rest.length := by simpa using enough
      have len : (rest.take k).length = k := by simp [room]
      have low := unsigned_lt (rest.take k)
      rw [len] at low
      simp only [Nat.add_one_sub_one, List.take_succ_cons, unsigned_cons, len,
        List.head?_cons, ne_eq, Option.some.injEq]
      by_cases zero : first = 0
      · simp [zero]; omega
      · have mag : 0 < first.toNat := by
          have ne : first.toNat ≠ 0 := fun h => zero (UInt8.toNat_inj.mp h)
          omega
        have high := Nat.mul_le_mul_right (256^k) mag
        simp only [Nat.one_mul] at high
        simp [zero]
        omega

/-- For every framed explicit descriptor of width 1–4, invoking the scalar
kernel on its six decoded words gives exactly VM.validDomain's verdict. -/
theorem validDomain_eq (w : UInt8) (fields : Bytes) (pos : 0 < w.toNat) (small : w.toNat ≤ 4)
    (size : fields.length = 6*w.toNat) :
    let word := fieldWord w.toNat fields
    validDomain w (word 0) (word 1) (word 2) (word 3) (word 4) (word 5) =
      VM.validDomain w.toNat fields := by
  let word := fieldWord w.toNat fields
  have fits (i : Nat) : (word i).toNat < 256^w.toNat := by
    rw [fieldWord_eq _ _ _ small]; apply field_fits
  have canonical : encoded w (word 0) (word 5) = true ↔ fields.head? ≠ some 0 := by
    rw [encoded_iff _ _ _ pos small]
    simp only [fits, and_true]
    simpa [word, fieldWord_eq _ _ _ small] using leading_byte w.toNat fields pos (by omega)
  change validDomain w (word 0) (word 1) (word 2) (word 3) (word 4) (word 5) = _
  apply Bool.eq_iff_iff.mpr
  simp only [validDomain, Bool.and_eq_true, canonical, decide_eq_true_eq, onCurve_iff,
    beq_iff_eq, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj,
    UInt32.toNat_mod, UInt32.reduceToNat, VM.validDomain, Id.run, pure, bne_iff_ne]
  simp only [word, fieldWord_eq _ _ _ small]
  constructor
  · exact fun ⟨bounds, _, equation⟩ => ⟨bounds, equation⟩
  · rintro ⟨bounds, equation⟩
    exact ⟨bounds, Nat.lt_of_lt_of_le (by decide : 0 < 5) bounds.1.1.1.1.1.1.2, equation⟩

end RegScript.VM.CurveWord

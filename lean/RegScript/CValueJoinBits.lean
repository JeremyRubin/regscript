import RegScript.Base
import RegScript.SLHFields

namespace RegScript.VM

/-- The harness interprets its source spans by this independent word
fold. For legal input lengths its value equals the VM's unbounded integer. -/
def readWord (bytes : Bytes) : UInt64 :=
  bytes.foldl (fun w b => w * 256 + b.toUInt64) 0

theorem readWord_correct (bytes : Bytes) (small : bytes.length ≤ 8) :
    (readWord bytes).toNat = unsigned bytes := by
  have fold : ∀ (bs : Bytes) (acc : Nat),
      bs.foldl (fun w b => w * 256 + b.toUInt64) (UInt64.ofNat acc) =
        UInt64.ofNat (bs.foldl (fun n b => n * 256 + b.toNat) acc) := by
    intro bs
    induction bs with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons]
      simpa using ih (acc * 256 + b.toNat)
  have v := fold bytes 0
  have bound : unsigned bytes < 2^64 := Nat.lt_of_lt_of_le (unsigned_lt bytes)
    (Nat.pow_le_pow_right (by decide : 0 < 256) small)
  change (bytes.foldl _ (UInt64.ofNat 0)).toNat = _
  rw [v]
  exact Nat.mod_eq_of_lt bound

/-- A representable word fits any width of at least 64 bits. -/
def fitsBits (value : UInt64) (bits : UInt8) : Bool :=
  bits ≥ 64 || value < (1 <<< bits.toUInt64)

theorem fitsBits_correct (v : UInt64) (n : UInt8) :
    fitsBits v n = decide (v.toNat < 2 ^ n.toNat) := by
  by_cases h : n.toNat < 64
  · have hw : ¬ (64 : UInt8) ≤ n := by simpa [UInt8.le_iff_toNat_le] using Nat.not_le_of_lt h
    have pw : 2 ^ n.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    simp [fitsBits, hw, UInt64.lt_iff_toNat_lt, UInt64.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt pw]
  · have hw : (64 : UInt8) ≤ n := by simpa [UInt8.le_iff_toNat_le] using Nat.le_of_not_lt h
    have bound := Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt h))
    simp [fitsBits, hw, bound]

@[export regscript_join_bits_fits]
def joinBitsFits (hi lo : UInt64) (shift out : UInt8) : Bool :=
  let bits := out * 8
  shift ≤ 64 && 1 ≤ out && out ≤ 8 && fitsBits lo shift && fitsBits lo bits &&
    fitsBits hi (if shift ≤ bits then bits - shift else 0)

private theorem shifted_fits (hi lo shift bits : Nat) (low : lo < 2 ^ shift) :
    hi * 2 ^ shift + lo < 2 ^ bits ↔ lo < 2 ^ bits ∧ hi < 2 ^ (bits - shift) := by
  by_cases le : shift ≤ bits
  · have sizes : 2 ^ bits = 2 ^ (bits - shift) * 2 ^ shift := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [sizes]
    have he : (hi * 2 ^ shift + lo) / 2 ^ shift = hi := by
      rw [Nat.mul_comm hi _, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt low, Nat.add_zero]
    have pos := Nat.two_pow_pos shift
    rw [← Nat.div_lt_iff_lt_mul pos, he]
    have blo : lo < 2 ^ bits := Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) le)
    simp [← sizes, blo]
  · have powers : 2 ^ bits ≤ 2 ^ shift := Nat.pow_le_pow_right (by decide) (by omega)
    have diff : bits - shift = 0 := by omega
    cases hi with
    | zero => simp [diff]
    | succ h =>
      have lower := Nat.le_mul_of_pos_left (2 ^ shift) (Nat.zero_lt_succ h)
      simp only [diff, Nat.pow_zero, Nat.succ_lt_succ_iff, Nat.not_lt_zero, and_false, iff_false]
      exact Nat.not_lt_of_ge (Nat.le_trans powers (Nat.le_trans lower (Nat.le_add_right _ _)))

theorem joinBitsFits_correct (hi lo : UInt64) (shift out : UInt8) :
    joinBitsFits hi lo shift out =
    decide (shift.toNat ≤ 64 ∧ 1 ≤ out.toNat ∧ out.toNat ≤ 8 ∧
      lo.toNat < 2 ^ shift.toNat ∧
      (hi.toNat <<< shift.toNat) + lo.toNat < 256 ^ out.toNat) := by
  by_cases width : out.toNat ≤ 8
  · have w : (out * 8).toNat = 8 * out.toNat := by
      rw [UInt8.toNat_mul]; change out.toNat * 8 % 256 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hdiff : (if shift ≤ out * 8 then out * 8 - shift else 0).toNat =
        8 * out.toNat - shift.toNat := by
      split <;> rename_i h
      · rw [UInt8.toNat_sub_of_le _ _ h, w]
      · simp only [UInt8.le_iff_toNat_le, w] at h
        change 0 = _; omega
    apply Bool.eq_iff_iff.mpr
    simp only [joinBitsFits, Bool.and_eq_true, fitsBits_correct, decide_eq_true_eq]
    rw [hdiff, w]
    simp only [UInt8.le_iff_toNat_le, Nat.shiftLeft_eq, and_assoc,
      show 256 ^ out.toNat = 2 ^ (8*out.toNat) by rw [Nat.pow_mul]]
    by_cases low : lo.toNat < 2 ^ shift.toNat
    · simp [shifted_fits _ _ _ _ low]
    · simp [low]
  · simp [joinBitsFits, UInt8.le_iff_toNat_le, width]


@[export regscript_join_bits_value]
def joinBitsValue (hi lo : UInt64) (shift : UInt8) : UInt64 :=
  if shift = 64 then lo else (hi <<< shift.toUInt64) + lo

theorem joinBitsValue_correct (hi lo : UInt64) (shift : UInt8) (s : shift.toNat ≤ 64)
    (fits : (hi.toNat <<< shift.toNat) + lo.toNat < 2 ^ 64) :
    (joinBitsValue hi lo shift).toNat = (hi.toNat <<< shift.toNat) + lo.toNat := by
  by_cases last : shift = 64
  · subst shift
    have h : hi.toNat * 2^64 + lo.toNat < 2^64 := by simpa [Nat.shiftLeft_eq] using fits
    have zero : hi.toNat = 0 := by omega
    simp [joinBitsValue, zero]
  · have less : shift.toNat < 64 := by
      have ne : shift.toNat ≠ 64 := fun h => last (UInt8.toNat_inj.mp h)
      omega
    have small : hi.toNat <<< shift.toNat < 2 ^ 64 := by omega
    simp [joinBitsValue, last, UInt64.toNat_add, UInt64.toNat_shiftLeft,
      Nat.mod_eq_of_lt less, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fits]

theorem joinBits_base (ctx : Context) (iter : Option Nat) (header hs ls shift out : UInt8)
    (st : Machine) (high low : Bytes) (hi lo : UInt64)
    (op : header.toNat / 16 = 4) (left : st.source iter hs = some high)
    (right : st.source iter ls = some low) (hlen : high.length ≤ 8) (llen : low.length ≤ 8)
    (hval : unsigned high = hi.toNat) (lval : unsigned low = lo.toNat) :
    base ctx 0 iter header [hs,ls,shift,out] st =
      if joinBitsFits hi lo shift out then
        st.write (header.toNat % 16) (bigEndian (joinBitsValue hi lo shift).toNat out.toNat)
      else none := by
  rw [joinBitsFits_correct]
  split <;> rename_i conditions
  · simp only [decide_eq_true_eq] at conditions
    obtain ⟨s, w1, w8, lowFits, totalFits⟩ := conditions
    have cap : 256 ^ out.toNat ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) w8
    rw [joinBitsValue_correct _ _ _ s (Nat.lt_of_lt_of_le totalFits cap)]
    simp [base, op, left, right, hlen, llen, s, w1, w8, hval, lval, lowFits, totalFits, guard]
  · simp only [Bool.not_eq_true, decide_eq_false_iff_not] at conditions
    simp [base, op, left, right, hlen, llen, hval, lval, guard]
    intro s w1 w8 lowFits totalFits
    exact (conditions ⟨s,w1,w8,lowFits,totalFits⟩).elim

end RegScript.VM

import RegScript.CSourceFrontend
import RegScript.CPolicyEncode
import RegScript.CSourcePolicyExecSign

namespace RegScript.CSource.PolicyExec.Word
open VM

private structure Word where
  wideLiteral : Bool
  capacity : Nat
  signBit : Nat
  shift : Nat
  byteSign : Nat

private def Word.lines (w : Word) := [
  "static _Bool put_word(Machine *m, unsigned int dst, uint64_t bits) {",
  s!"    uint8_t encoded[{w.capacity}];", "    size_t n = 0;",
  "    _Bool negative = (bits & ((" ++ (if w.wideLiteral then "1ULL" else "1UL") ++
    ") << " ++ toString w.signBit ++ ")) != 0;",
  "    uint64_t magnitude = negative ? 0 - bits : bits;",
  s!"    for (; magnitude; magnitude >>= {w.shift})",
  "        encoded[n++] = (uint8_t)magnitude;",
  s!"    if (n && (encoded[n - 1] & {w.byteSign}))",
  s!"        encoded[n++] = negative ? {w.byteSign} : 0;", "    else if (negative)",
  s!"        encoded[n - 1] |= {w.byteSign};", "    return rs_write_value(m, dst, (RsSpan){encoded, n});", "}"]

private def word : {b : Word // cHandlerLines! "policy.c" "put_word" = b.lines} := by
  first
  | exact ⟨⟨true, 9, 63, 8, 128⟩, by decide +kernel⟩
  | exact ⟨⟨false, 9, 63, 8, 128⟩, by decide +kernel⟩

private def digits (shift : UInt64) : Nat → UInt64 → Option Bytes
  | 0, m => if m = 0 then some [] else none
  | n+1, m => if m = 0 then some [] else (digits shift n (m >>> shift)).map (m.toUInt8 :: ·)

/-- Reconstruct the bytes passed to rs_write_value by put_word.
The loop visits each little-endian magnitude byte in its allocated buffer. -/
def encode (bits : UInt64) : Option Bytes := do
  let w := word.val
  let neg := bits &&& (1 <<< w.signBit.toUInt64) != 0
  let magnitude := if neg then 0 - bits else bits
  let bs ← digits w.shift.toUInt64 w.capacity magnitude
  let sign := w.byteSign.toUInt8
  match bs.reverse with
  | [] => if neg then none else some []
  | high :: rest =>
    if high &&& sign != 0 then
      if bs.length < w.capacity then some (bs ++ [if neg then sign else 0]) else none
    else if neg then some (((high ||| sign) :: rest).reverse) else some bs

def encodeBool (b : Bool) := encode (if b then 1 else 0)

theorem encodeBool_eq (b : Bool) : encodeBool b = some (boolValue b) := by
  cases b <;> decide +kernel

private def raw (n : Nat) : Bytes :=
  if n = 0 then [] else n.toUInt8 :: raw (n / 256)
termination_by n
decreasing_by omega

private theorem raw_nonempty {n : Nat} (pos : n ≠ 0) : raw n ≠ [] := by
  rw [raw.eq_def, if_neg pos]; simp

private theorem raw_size (fuel n : Nat) (bound : n < 256^fuel) : (raw n).length ≤ fuel := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simp at bound; omega
    simp [this, raw.eq_def]
  | succ k ih =>
    rw [raw.eq_def]
    split
    · simp
    · have b := ih (n/256) (by rw [Nat.pow_succ] at bound; omega)
      simp; omega

private theorem digits_raw (fuel : Nat) (w : UInt64) (bound : w.toNat < 256^fuel) :
    digits 8 fuel w = some (raw w.toNat) := by
  induction fuel generalizing w with
  | zero =>
    have h : w = 0 := UInt64.toNat.inj (by simp at bound; change _ = 0; omega)
    simp [h, digits, raw.eq_def]
  | succ k ih =>
    by_cases zero : w = 0
    · simp [zero, digits, raw.eq_def]
    · have nz : w.toNat ≠ 0 := fun h => zero (UInt64.toNat.inj h)
      have shift : (w >>> (8 : UInt64)).toNat = w.toNat / 256 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have smaller := ih (w >>> 8) (by rw [shift, Nat.pow_succ] at *; omega)
      rw [digits, if_neg zero, smaller, raw.eq_def w.toNat, if_neg nz, shift]
      rfl

private def signedBytes (bs : Bytes) (negative : Bool) : Bytes :=
  match bs.reverse with
  | [] => []
  | high :: rest =>
    if high &&& 128 != 0 then bs ++ [if negative then 128 else 0]
    else if negative then (((high ||| 128) :: rest).reverse) else bs

private theorem signed_cons (b : UInt8) {bs : Bytes} (nonempty : bs ≠ []) (negative : Bool) :
    signedBytes (b :: bs) negative = b :: signedBytes bs negative := by
  cases rev : bs.reverse with
  | nil => simp_all
  | cons top rest => cases negative <;> simp [signedBytes, rev] <;> split <;> simp_all

private theorem signed_raw (n : Nat) (negative : Bool) (nz : n ≠ 0) :
    signedBytes (raw n) negative = PolicyNumber.encodeMagnitude n negative := by
  by_cases small : n < 256
  · have tab : ∀ i : Fin 256, ∀ b : Bool, i.val ≠ 0 →
        signedBytes (raw i.val) b = PolicyNumber.encodeMagnitude i.val b := by decide +kernel
    exact tab ⟨n,small⟩ negative nz
  · rw [raw.eq_def n, if_neg nz, signed_cons _ (raw_nonempty (by omega)) negative,
      signed_raw (n/256) negative (by omega), PolicyNumber.encodeMagnitude.eq_def n negative]
    simp [small, show ¬ n < 128 by omega]
termination_by n
decreasing_by omega

/-- Every signed machine word fits the local buffer. The extra byte is
available even when the eighth magnitude byte carries a high bit. -/
theorem encode_eq (w : UInt64) : encode w = some (CPolicyEncode.encodeBits w) := by
  let negative := CPolicyEncode.negative w
  let m := CPolicyEncode.magnitude w
  have neg : (w &&& (1 <<< (63 : UInt64)) != 0) = negative := Sign.negative w
  have hi : m.toNat < 256^8 := m.toNat_lt
  have room := raw_size 8 m.toNat hi
  have ds := digits_raw 9 m (by omega)
  by_cases zero : w = 0
  · subst w; decide +kernel
  · have nz : m.toNat ≠ 0 := by
      intro h
      have eq : m = 0 := UInt64.toNat.inj h
      dsimp [m, CPolicyEncode.magnitude, CPolicyEncode.negative] at eq
      by_cases high : w ≥ 0x8000000000000000
      · simp only [high, decide_true, ↓reduceIte] at eq
        have eqNat := congrArg UInt64.toNat eq
        simp only [UInt64.toNat_sub, UInt64.toNat_zero] at eqNat
        have := w.toNat_lt
        change 9223372036854775808 ≤ w.toNat at high
        omega
      · simp [high] at eq
        exact zero eq
    have signed := (signed_raw m.toNat negative nz).trans (CPolicyEncode.chunks_eq m negative)
    unfold encode
    simp only [show word.val.signBit.toUInt64 = 63 from rfl, show word.val.capacity = 9 from rfl,
      show word.val.shift.toUInt64 = 8 from rfl, show word.val.byteSign.toUInt8 = 128 from rfl, bind]
    rw [neg, show (if negative then 0-w else w) = m from rfl, ds]
    simp only [Option.bind_some, CPolicyEncode.encodeBits, zero, ↓reduceIte]
    change _ = some (CPolicyEncode.chunks m negative)
    rw [← signed]
    cases rev : (raw m.toNat).reverse with
    | nil => exact (raw_nonempty nz (by simpa using rev)).elim
    | cons top rest =>
      simp only [signedBytes, rev]
      change (if top &&& 128 != 0 then (if (raw m.toNat).length < 9 then _ else _) else _) = _
      have fits : (raw m.toNat).length < 9 := by omega
      cases negative <;> simp [fits] <;> split <;> rfl

end RegScript.CSource.PolicyExec.Word

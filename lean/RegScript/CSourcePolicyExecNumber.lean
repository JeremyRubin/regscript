import RegScript.CSourceFrontend
import RegScript.CPolicyWord

namespace RegScript.CSource.PolicyExec.Number
open VM

private structure Format where
  maxWidth : Nat
  magnitudeBytes : Nat
  sign : Nat
  shift : Nat

private def Format.lines (f : Format) (one : String) := [
  "static _Bool script_number(RsSpan v, uint64_t *out) {",
  s!"    if (v.len > {f.maxWidth} || (v.len == {f.maxWidth} && (v.data[{f.magnitudeBytes}] & {f.sign-1})))",
  "        return 0;",
  s!"    _Bool negative = v.len && (v.data[v.len - 1] & {f.sign});",
  "    uint64_t magnitude = 0;",
  "    for (size_t i = 0; i < v.len && i < " ++ toString f.magnitudeBytes ++ "; ++i) {",
  s!"        unsigned int mask = i + 1 == v.len ? {f.sign-1} : 255;",
  s!"        magnitude |= (uint64_t)(v.data[i] & mask) << ({f.shift} * i);",
  "    }",
  "    if (magnitude > (" ++ one ++ " << 63) || (magnitude == (" ++ one ++ " << 63) && !negative))",
  "        return 0;", "    *out = negative ? 0 - magnitude : magnitude;", "    return 1;", "}"]

private def format : {f : Format // (["(1ULL)", "(1UL)", "1ULL", "1UL"].any (fun lit =>
    cHandlerLines! "policy.c" "script_number" == f.lines lit)) = true} :=
  ⟨⟨9,8,128,8⟩, by decide +kernel⟩

/-- Each C iteration deposits an eight-bit digit at its own position. The
last byte removes the sign, and index eight never contributes magnitude. -/
private def loop (i : Nat) (acc : UInt64) : Bytes → UInt64
  | [] => acc
  | b :: rest =>
    if i < format.val.magnitudeBytes then
      let mask : UInt8 := if rest.isEmpty then (format.val.sign-1).toUInt8 else 255
      loop (i+1) (acc ||| ((b &&& mask).toUInt64 <<< (format.val.shift*i).toUInt64)) rest
    else acc

def decode (bs : Bytes) : Option UInt64 :=
  if bs.length > format.val.maxWidth || (bs.length == format.val.maxWidth &&
      (bs[format.val.magnitudeBytes]?.getD 0 &&& (format.val.sign-1).toUInt8) != 0) then none
  else
    let negative := (bs.getLast?.getD 0 &&& format.val.sign.toUInt8) != 0
    let m := loop 0 0 bs
    let sign : UInt64 := (1 : UInt64) <<< (63 : UInt64)
    if m > sign || (m == sign && !negative) then none else some (if negative then 0-m else m)

private theorem deposit (i : Nat) (sh : i ≤ 56) (a : UInt64) (b : UInt8) (low : a.toNat < 2^i) :
    (a ||| (b.toUInt64 <<< i.toUInt64)).toNat = a.toNat + b.toNat * 2^i := by
  have count : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (by change i < 2^64; omega)
  have max := Nat.pow_le_pow_right (n := 2) (by decide) sh
  have upper := Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos i)
  have fit : b.toNat * 2^i < 2^64 := by omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, count, show i % 64 = i from Nat.mod_eq_of_lt (by omega),
    UInt8.toNat_toUInt64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit, Nat.or_comm,
    Nat.mul_comm b.toNat, ← Nat.two_pow_add_eq_or_of_lt low]
  omega

private theorem byteSign (b : UInt8) : b &&& 128 = 0 ↔ ¬128 ≤ b := by
  have t : ∀ i : Fin 256, i.val.toUInt8 &&& 128 = 0 ↔ ¬128 ≤ i.val.toUInt8 := by decide +kernel
  simpa using t ⟨b.toNat, b.toNat_lt⟩

private theorem byteMask (b : UInt8) : b &&& 127 = b % 128 ∧ b &&& 255 = b := by
  have t : ∀ i : Fin 256, i.val.toUInt8 &&& 127 = i.val.toUInt8 % 128 ∧
      i.val.toUInt8 &&& 255 = i.val.toUInt8 := by decide +kernel
  simpa using t ⟨b.toNat, b.toNat_lt⟩

private def refMagnitude (bs : Bytes) : UInt64 :=
  match bs.reverse with
  | [] => 0
  | t :: rest => rest.foldl CPolicyWord.appendDigit (t % 128).toUInt64

private theorem depositAt (i : Nat) (sh : i ≤ 7) (a : UInt64) (b : UInt8) (low : a.toNat < 2^(8*i)) :
    (a ||| (b.toUInt64 <<< (8*i).toUInt64)).toNat = a.toNat + b.toNat * 2^(8*i) :=
  deposit (8*i) (by omega) a b low

private def accumulate (i acc : Nat) : Bytes → Nat
  | [] => acc
  | b :: rest =>
    if i < 8 then
      let digit := if rest.isEmpty then (b % 128).toNat else b.toNat
      accumulate (i+1) (acc + digit * 2^(8*i)) rest
    else acc

private theorem loop_nat (i : Nat) (a : UInt64) (bs : Bytes) (low : a.toNat < 2^(8*i)) :
    (loop i a bs).toNat = accumulate i a.toNat bs := by
  induction bs generalizing i a with
  | nil => rfl
  | cons b rest ih =>
    by_cases used : i < 8
    · let d := b &&& (if rest.isEmpty then (127 : UInt8) else 255)
      have byte : d.toNat = (if rest.isEmpty then (b % 128).toNat else b.toNat) := by
        cases rest <;> simp [d, (byteMask b).1, (byteMask b).2]
      let next := a ||| (d.toUInt64 <<< (8*i).toUInt64)
      have get : next.toNat = a.toNat + d.toNat * 2^(8*i) := depositAt i (by omega) a d low
      have bound : next.toNat < 2^(8*(i+1)) := by
        rw [get, Nat.mul_add, Nat.mul_one, Nat.pow_add]
        have cap := Nat.mul_le_mul_right (2^(8*i)) (show d.toNat ≤ 255 by have := d.toNat_lt; omega)
        omega
      change (if i < 8 then loop (i+1) next rest else a).toNat = _
      rw [if_pos used, ih _ _ bound, get, byte]
      simp [accumulate, used]
    · simp [loop, accumulate, format, used]

local macro "magnitude_case" : tactic => `(tactic|
  (apply UInt64.toNat.inj
   rw [loop_nat _ _ _ (by decide)]
   simp [accumulate, refMagnitude, CPolicyWord.appendDigit, UInt64.toNat_add, UInt64.toNat_mul,
     UInt8.toNat_mod] <;> omega))

local syntax "magnitude_rest " ident ident : tactic
local macro_rules
  | `(tactic| magnitude_rest $tail:ident $bound:ident) => `(tactic|
    first
    | (have := $bound; simp only [List.length_cons] at this; omega)
    | (cases ($tail) with
       | nil => magnitude_case
       | cons byte more =>
         have := byte.toNat_lt
         magnitude_rest more $bound))

set_option maxHeartbeats 8000000 in
private theorem magnitude_eq (bs : Bytes) (short : bs.length ≤ 9) : loop 0 0 bs = refMagnitude bs := by
  cases bs with
  | nil => rfl
  | cons head more =>
    have := head.toNat_lt
    magnitude_rest more short

private def checked (m : UInt64) (negative : Bool) : Option UInt64 :=
  if m > ((1 : UInt64) <<< (63 : UInt64)) || (m == ((1 : UInt64) <<< (63 : UInt64)) && !negative) then none
  else some (if negative then 0-m else m)

private theorem checked_eq (m : UInt64) (negative : Bool) : checked m negative =
    (if CPolicyWord.fits negative m then some (CPolicyWord.finishWord negative m) else none) := by
  have sign : ((1 : UInt64) <<< (63 : UInt64)) = 0x8000000000000000 := rfl
  cases negative <;> simp [checked, sign, CPolicyWord.fits, CPolicyWord.finishWord,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  all_goals split <;> split <;> simp_all <;> omega

private theorem flag (b : UInt8) : (b &&& 128 != 0) = decide (128 ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [bne, byteSign]

local macro "finish_bits" : tactic => `(tactic|
  (simp [refMagnitude, CPolicyWord.decodeBits, (byteMask _).1, flag, checked_eq] <;>
    (repeat' split <;> simp_all)))

local syntax "finish_rest " ident ident : tactic
local macro_rules
  | `(tactic| finish_rest $tail:ident $bound:ident) => `(tactic|
    first
    | (have := $bound; simp only [List.length_cons] at this; omega)
    | (cases ($tail) with
       | nil => finish_bits
       | cons _ more => finish_rest more $bound))

theorem decode_eq (bs : Bytes) : decode bs = CPolicyWord.decodeBits bs := by
  by_cases short : bs.length ≤ 9
  · change (if bs.length > 9 || (bs.length == 9 && (bs[8]?.getD 0 &&& 127) != 0) then none
      else checked (loop 0 0 bs) (bs.getLast?.getD 0 &&& 128 != 0)) = _
    rw [magnitude_eq bs short]
    cases bs with
    | nil => rfl
    | cons _ more => finish_rest more short
  · simp [decode, format, CPolicyWord.decodeBits, short, Nat.lt_of_not_ge short]

end RegScript.CSource.PolicyExec.Number

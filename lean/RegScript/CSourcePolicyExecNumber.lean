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
  "static _Bool word(RsSpan v, uint64_t *out) {",
  s!"    if (v.len > {f.maxWidth} || (v.len == {f.maxWidth} && (v.data[{f.magnitudeBytes}] & {f.sign-1})))",
  "        return 0;",
  s!"    _Bool negative = v.len && (v.data[v.len - 1] & {f.sign});",
  "    uint64_t magnitude = 0;",
  "    for (size_t i = 0; i < v.len && i < " ++ toString f.magnitudeBytes ++ "; ++i) {",
  s!"        unsigned int mask = i + 1 == v.len ? {f.sign-1} : 255;",
  s!"        magnitude |= (uint64_t)(v.data[i] & mask) << ({f.shift} * i);",
  "    }",
  "    if (magnitude > ((" ++ one ++ ") << 63) || (magnitude == ((" ++ one ++ ") << 63) && !negative))",
  "        return 0;", "    *out = negative ? 0 - magnitude : magnitude;", "    return 1;", "}"]

private def format : {f : Format // (["1ULL","1UL"].any (fun lit =>
    cHandlerLines! "policy.c" "word" == f.lines lit)) = true} :=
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

private theorem topSign (b : UInt8) : b &&& 128 = 0 ↔ ¬128 ≤ b := by bv_decide

local macro "fixed_word" b:ident : tactic => `(tactic|
  (by_cases top : 128 ≤ $b <;>
    simp [decode, format, loop, CPolicyWord.decodeBits, CPolicyWord.fits, CPolicyWord.finishWord,
      CPolicyWord.appendDigit, List.reverse_cons, List.foldl, topSign, top] <;>
    (repeat' split <;> simp_all [topSign]) <;> bv_decide))

local syntax "remaining_digits " ident ident ident : tactic
local macro_rules
  | `(tactic| remaining_digits $tail:ident $last:ident $bound:ident) => `(tactic|
    first
    | (have := $bound; simp only [List.length_cons] at this; omega)
    | (cases ($tail) with
       | nil => fixed_word $last
       | cons byte more => remaining_digits more byte $bound))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem decode_eq (bs : Bytes) : decode bs = CPolicyWord.decodeBits bs := by
  by_cases big : bs.length > 9
  · simp [decode, format, big, CPolicyWord.decodeBits, Nat.not_le_of_lt big]
  have short : bs.length ≤ 9 := by omega
  clear big
  -- Each fixed-width case keeps all bytes symbolic.
  cases bs with
  | nil => rfl
  | cons head rest => remaining_digits rest head short

end RegScript.CSource.PolicyExec.Number

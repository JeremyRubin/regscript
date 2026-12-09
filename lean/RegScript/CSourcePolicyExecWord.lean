import RegScript.CSourceFrontend
import RegScript.Policy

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

end RegScript.CSource.PolicyExec.Word

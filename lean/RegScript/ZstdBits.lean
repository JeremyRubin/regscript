import Std

/-! Bit positions are absolute, counted from the low bit of the first byte.
A forward header starts at zero. A backward stream starts just below its
final one bit. Neither can use a byte outside its own input slice. -/
namespace RegScript.Zstd

abbrev ReadBits := ByteArray → Nat → Nat → Nat

def slice (input : ByteArray) (offset count : Nat) : Option ByteArray := do
  guard (offset + count ≤ input.size)
  return input.extract offset (offset + count)

def byteAt (input : ByteArray) (i : Nat) : Nat :=
  (input[i]?.getD 0).toNat

def little (input : ByteArray) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => byteAt input offset + 256 * little input (offset + 1) n

def le (input : ByteArray) (offset width : Nat) : Option Nat := do
  guard (offset + width ≤ input.size)
  return little input offset width

def bitRead (input : ByteArray) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (byteAt input (offset / 8) >>> (offset % 8)) % 2 +
      2 * bitRead input (offset + 1) n

def startBits (input : ByteArray) : Option Nat := do
  let last ← input[input.size - 1]?
  guard (last ≠ 0)
  return 8 * (input.size - 1) + last.toNat.log2

def field (read : ReadBits) (input : ByteArray) (left width : Nat) : Option (Nat × Nat) := do
  guard (width ≤ left)
  return (read input (left - width) width, left - width)

end RegScript.Zstd

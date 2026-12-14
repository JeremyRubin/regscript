import Std.Tactic.BVDecide

namespace RegScript.WordEncoding

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- Read a big-endian magnitude, using the same shift and OR as the word reader. -/
def readBE (bytes : List Byte) : Word :=
  bytes.foldl (fun acc byte => (acc <<< (8#64)) ||| byte.zeroExtend 64) 0

/-- Emit the low bytes of a word, least significant byte first. -/
def bytesLE : Nat → Word → List Byte
  | 0, _ => []
  | n + 1, x => x.truncate 8 :: bytesLE n ((x.extractLsb' 8 56).zeroExtend 64)

def readLE (bytes : List Byte) : Word := readBE bytes.reverse

def registerBytes (x : Word) := (bytesLE 8 x).reverse

/-- All 64 bits, including the sign bit, survive a register write and read. -/
theorem register_roundtrip (x : Word) : readBE (registerBytes x) = x := by
  simp [registerBytes, bytesLE, readBE, List.foldl]
  bv_decide

/-- LOAD32 reads exactly four witness bytes and zero-extends the unsigned value. -/
theorem load32 (a b c d : Byte) :
    readLE [a, b, c, d] = (d ++ c ++ b ++ a).zeroExtend 64 := by
  simp [readLE, readBE, List.foldl]
  bv_decide

/-- The CompactSize encoder selects the shortest permitted payload width. -/
def packCompact (x : Word) : List Byte :=
  if x < 253 then [x.truncate 8]
  else if x ≤ 0xffff then 253 :: bytesLE 2 x
  else if x ≤ 0xffffffff then 254 :: bytesLE 4 x
  else 255 :: bytesLE 8 x

/-- Parse a single canonical CompactSize integer, requiring the exact width
selected by its marker. A VM stream parser leaves subsequent fields unread. -/
def unpackCompact : List Byte → Option Word
  | [a] => if a < 253 then some (a.zeroExtend 64) else none
  | [253, a, b] => let x := readLE [a, b]; if x ≥ 253 then some x else none
  | [254, a, b, c, d] =>
      let x := readLE [a, b, c, d]; if x > 0xffff then some x else none
  | [255, a, b, c, d, e, f, g, h] =>
      let x := readLE [a, b, c, d, e, f, g, h]; if x > 0xffffffff then some x else none
  | _ => none

/-- PACKCOMPACT followed by LOADCOMPACT recovers every unsigned 64-bit word. -/
theorem compact_roundtrip (x : Word) : unpackCompact (packCompact x) = some x := by
  unfold packCompact
  repeat' split
  all_goals simp [bytesLE, unpackCompact, readLE, readBE, List.foldl] <;> bv_decide

end RegScript.WordEncoding

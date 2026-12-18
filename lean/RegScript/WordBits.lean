import Std

/-! The compact decoder consumes fields from the high end of a word.
The same inputs drive the reader, the C printer and the tree check. -/
namespace RegScript.RestrictedC

structure BitStart where
  tailBytes : Nat
  byteBits : Nat

def startProgram : BitStart := ⟨1, 8⟩

def BitStart.eval (p : BitStart) (log2 : Nat → Nat) (input : ByteArray) : Option Nat := do
  guard (input.size ≠ 0)
  let pos := input.size - p.tailBytes
  let last ← input[pos]?
  guard (last ≠ 0)
  return pos * p.byteBits + log2 last.toNat

def startBitsC :=
  let pos := s!"in.n - {startProgram.tailBytes}"
  String.intercalate "\n" [
    "static bool start_bits(Bits *b, Input in)", "{",
    s!"    if (!in.n || !in.p[{pos}]) return false;",
    "    b->base = in.p;",
    s!"    b->left = (unsigned)({pos}) * {startProgram.byteBits} + floor_log2(in.p[{pos}]);",
    "    return true;", "}"]

structure LookProgram where
  bytes : Nat
  byteBits : Nat

def lookProgram : LookProgram := ⟨8, 8⟩

def LookProgram.half (p : LookProgram) := p.bytes / 2
def LookProgram.halfBits (p : LookProgram) := p.half * p.byteBits
def LookProgram.lastBits (p : LookProgram) := (p.bytes - 1) * p.byteBits
def LookProgram.mask (p : LookProgram) := p.byteBits - 1
def LookProgram.count (p : LookProgram) (left : Nat) := (left + p.mask) / p.byteBits
def LookProgram.padding (p : LookProgram) (left : Nat) :=
  ((2^32 - left % 2^32) % 2^32) &&& p.mask

def LookProgram.short (p : LookProgram) (byte : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (p.short byte i >>> p.byteBits) ||| (byte i <<< p.lastBits)

def LookProgram.eval (p : LookProgram) (byte read32 : Nat → Nat) (left : Nat) : Nat :=
  let n := p.count left
  let word := if n ≥ p.bytes then
      let first := n - p.bytes
      read32 first ||| (read32 (first + p.half) <<< p.halfBits)
    else p.short byte n
  (word <<< p.padding left) % 2^64

def lookC :=
  let p := lookProgram
  String.intercalate "\n" [
    "Z16_INLINE uint64_t look(const Bits *b)", "{",
    s!"    unsigned n = (b->left + {p.mask}) / {p.byteBits};",
    "    uint64_t word;",
    s!"    if (n >= {p.bytes}) " ++ "{",
    s!"        const uint8_t *p = b->base + n - {p.bytes};",
    s!"        word = le32(p) | ((uint64_t)le32(p + {p.half}) << {p.halfBits});",
    "    } else {",
    "        word = 0;",
    "        for (unsigned i = 0; i < n; ++i)",
    s!"            word = (word >> {p.byteBits}) | ((uint64_t)b->base[i] << {p.lastBits});",
    "    }",
    s!"    return word << ((0u - b->left) & {p.mask});", "}"]

/-- Two right shifts permit a zero-width read without a shift by 64.
The caller bounds the result before its conversion to unsigned. -/
structure FieldProgram where
  splitAt : Nat

def fieldProgram : FieldProgram := ⟨1⟩

def FieldProgram.rest (p : FieldProgram) := 64 - p.splitAt

def FieldProgram.eval (p : FieldProgram) (word width : Nat) : Nat × Nat :=
  ((word >>> p.splitAt) >>> (p.rest - width), (word <<< width) % 2^64)

def fieldC :=
  let p := fieldProgram
  String.intercalate "\n" [
    "static unsigned field(uint64_t *word, unsigned width)", "{",
    s!"    unsigned value = (unsigned)((*word >> {p.splitAt}) >> ({p.rest} - width));",
    "    *word <<= width;",
    "    return value;", "}"]

structure OffsetProgram where
  repeats : Nat
  firstCode : Nat
  decrement : Nat
  moveAbove : Nat

def resolveProgram : OffsetProgram := ⟨3, 1, 1, 1⟩

def OffsetProgram.index (p : OffsetProgram) (value : Nat) (noLit : Bool) :=
  if value ≤ p.repeats then value - p.firstCode + noLit.toNat else p.repeats

def OffsetProgram.eval (p : OffsetProgram) (value : Nat) (noLit : Bool)
    (first second third : Nat) : Nat × Nat × Nat :=
  let i := p.index value noLit
  if i = 0 then (first, second, third) else
    let offset := if value ≤ p.repeats then
        if i = p.repeats then first - p.decrement else if i = 1 then second else third
      else value - p.repeats
    (offset, first, if i > p.moveAbove then second else third)

def resolveOffsetC :=
  let p := resolveProgram
  String.intercalate "\n" [
    "Z16_INLINE unsigned resolve_offset(unsigned value, bool no_literals, unsigned recent[3])", "{",
    "    /* When no literals precede a match, codes 1..3 select the second,",
    "     * third and first-minus-one offsets respectively. */",
    s!"    unsigned index = {p.repeats}, offset;",
    s!"    if (value <= {p.repeats}) " ++ "{",
    s!"        index = value - {p.firstCode} + no_literals;",
    "        if (!index) return recent[0];",
    s!"        offset = index == {p.repeats} ? recent[0] - {p.decrement} : recent[index];",
    "    } else {",
    s!"        offset = value - {p.repeats};",
    "    }",
    s!"    if (index > {p.moveAbove}) recent[2] = recent[1];",
    "    recent[1] = recent[0];",
    "    recent[0] = offset;",
    "    return offset;", "}"]

end RegScript.RestrictedC

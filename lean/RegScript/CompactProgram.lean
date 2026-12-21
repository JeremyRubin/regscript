import RegScript.CursorPrograms

/-! CompactSize reads use a marker byte, a length-bounded little-endian
loop and a width-dependent minimality test. Readers discard the output
and cursor of a failed read, including a failed final comparison. -/
namespace RegScript.RestrictedC

inductive CompactLimit where
  | literal32 (n : Nat)
  | literal64 (n : Nat)
  | power (bits : Nat)
  | forWidth (width : Nat) (yes no : CompactLimit)

def CompactLimit.eval (w : Nat) : CompactLimit → Nat
  | .literal32 n | .literal64 n => n
  | .power bits => 1 <<< bits
  | .forWidth width yes no => if w = width then yes.eval w else no.eval w

structure CompactProgram where
  marker : Nat
  widthBase : Nat
  initial : Nat
  stride : Nat
  minimum : CompactLimit

def compactProgram : CompactProgram where
  marker := 253
  widthBase := 2
  initial := 0
  stride := 8
  minimum := .forWidth 2 (.literal32 253) (.forWidth 4 (.literal64 65536) (.power 32))

def CompactProgram.width (c : CompactProgram) (b : UInt8) := c.widthBase <<< (b.toNat - c.marker)

def CompactProgram.accumulate (c : CompactProgram) (i value : Nat) : List UInt8 → Nat
  | [] => value
  | b :: bs =>
    c.accumulate (i+1) ((value ||| b.toNat <<< (c.stride * i)) % 2^64) bs

/-- The successful payload action must provide exactly the requested
number of bytes from the current cursor. -/
def CompactProgram.run (c : CompactProgram) (byte : α → Option (UInt8 × α))
    (payload : α → Nat → Option (List UInt8 × α)) (r : α) : Option (Nat × α) := do
  let (tag, afterTag) ← byte r
  if tag.toNat < c.marker then return (tag.toNat, afterTag)
  let width := c.width tag
  let (bytes, next) ← payload afterTag width
  let n := c.accumulate 0 c.initial bytes
  guard (c.minimum.eval width ≤ n)
  return (n, next)

private def CompactLimit.render : CompactLimit → String
  | .literal32 n => s!"{n}u"
  | .literal64 n => s!"UINT64_C({n})"
  | .power bits => s!"UINT64_C(1) << {bits}"
  | .forWidth width yes no => s!"width == {width} ? {yes.render} : {no.render}"

private def CompactProgram.render (c : CompactProgram) :=
  String.intercalate "\n" [
    "bool rs_compact(Reader *r, uint64_t *out)", "{", "    uint8_t marker;",
    "    if (!rs_byte(r, &marker)) return false;",
    s!"    if (marker < {c.marker}) " ++ "{",
    "        *out = marker;", "        return true;", "    }",
    s!"    unsigned width = {c.widthBase}u << (marker - {c.marker});",
    "    RsSpan payload;", "    if (!rs_take(r, width, &payload)) return false;",
    s!"    uint64_t value = {c.initial};",
    s!"    for (unsigned i = 0; i < width; ++i) value |= (uint64_t)payload.data[i] << ({c.stride} * i);",
    "    *out = value;", s!"    return value >= ({c.minimum.render});", "}"]

def rsCompactC := compactProgram.render

/-- Check the wide length before narrowing it to the platform's size_t. -/
inductive LiteralTest where
  | fits | take
  | andThen (first second : LiteralTest)

def literalProgram : LiteralTest := .andThen .fits .take

def LiteralTest.eval (n : Nat) (take : Nat → CSource.Reader → Option CSource.Reader) :
    LiteralTest → CSource.Reader → Option CSource.Reader
  | .fits, r => if n ≤ r.len - r.pos then some r else none
  | .take, r => take n r
  | .andThen a b, r => (a.eval n take r).bind (b.eval n take)

private def LiteralTest.render : LiteralTest → String
  | .fits => "len <= r->bytes.len - r->pos"
  | .take => "rs_take(r, (size_t)len, NULL)"
  | .andThen a b => a.render ++ " && " ++ b.render

def skipLiteralC := String.intercalate "\n" ["static bool skip_literal(Reader *r, uint64_t len)",
  "{", "    return " ++ literalProgram.render ++ ";", "}"]

end RegScript.RestrictedC

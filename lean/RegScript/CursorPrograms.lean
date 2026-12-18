/-! Cursor primitives for the instruction reader and compact decoder.
The output on rejection is the one in scope when the guard runs. -/
namespace RegScript.CSource

/-- Offsets into a single immutable byte allocation. A null pointer is
permitted for an empty span. The output objects of the two C helpers are
valid, disjoint from the reader and distinct from the byte allocation. -/
structure Span where
  data : Option Nat
  len : Nat
  deriving DecidableEq, Repr

structure Reader extends Span where
  pos : Nat
  deriving DecidableEq, Repr

def Reader.skip (r : Reader) (n : Nat) : Reader := {r with pos := r.pos + n}

end RegScript.CSource

namespace RegScript.RestrictedC
open CSource (Reader Span)

inductive CursorKind where | span | byte | input

/-- Only the span reader has a nullable output. The decoder advances
its data pointer and decrements a separate count of bytes left. -/
inductive CursorOp : CursorKind → Type where
  | checkSpan : CursorOp .span
  | borrow : CursorOp .span
  | skip : CursorOp .span
  | checkByte : CursorOp .byte
  | loadAndIncrement : CursorOp .byte
  | checkCount : CursorOp .input
  | save : CursorOp .input
  | advance : CursorOp .input
  | consume : CursorOp .input

def rsTake : List (CursorOp .span) := [.checkSpan, .borrow, .skip]
def rsByte : List (CursorOp .byte) := [.checkByte, .loadAndIncrement]
def zstdTake : List (CursorOp .input) := [.checkCount, .save, .advance, .consume]

def runSpan (n : Nat) : List (CursorOp .span) → Reader → Option Span →
    Bool × Reader × Option Span
  | [], r, out => (true, r, out)
  | .checkSpan :: ops, r, out =>
    if n > r.len - r.pos then (false, r, out) else runSpan n ops r out
  | .borrow :: ops, r, out =>
    runSpan n ops r (out.map fun _ => ⟨r.data.map (· + r.pos), n⟩)
  | .skip :: ops, r, out => runSpan n ops (r.skip n) out

/-- Invalid addresses yield none, distinct from a checked end of input. -/
def runByte (memory : List UInt8) : List (CursorOp .byte) → Reader → UInt8 →
    Option (Bool × Reader × UInt8)
  | [], r, out => some (true, r, out)
  | .checkByte :: ops, r, out =>
    if r.pos = r.len then some (false, r, out) else runByte memory ops r out
  | .loadAndIncrement :: ops, r, _ => do
    let base ← r.data
    let b ← memory[base + r.pos]?
    runByte memory ops (r.skip 1) b

/-- Return the saved pointer together with both fields of the next Input.
The decoder observes failure by a null result. -/
def runInput (n : Nat) : List (CursorOp .input) → Nat → Nat → Option Nat →
    Option (Nat × Nat × Nat)
  | [], pos, left, saved => saved.map fun p => (p, pos, left)
  | .checkCount :: ops, pos, left, saved =>
    if n > left then none else runInput n ops pos left saved
  | .save :: ops, pos, left, _ => runInput n ops pos left (some pos)
  | .advance :: ops, pos, left, saved => runInput n ops (pos+n) left saved
  | .consume :: ops, pos, left, saved => runInput n ops pos (left-n) saved

private def CursorOp.render : CursorOp k → String
  | .checkSpan => "if (n > r->bytes.len - r->pos) return false;"
  | .borrow => "if (out) *out = (RsSpan){r->bytes.data ? r->bytes.data + r->pos : NULL, n};"
  | .skip => "r->pos += n;"
  | .checkByte => "if (r->pos == r->bytes.len) return false;"
  | .loadAndIncrement => "*out = r->bytes.data[r->pos++];"
  | .checkCount => "if (n > in->n) return NULL;"
  | .save => "const uint8_t *p = in->p;"
  | .advance => "in->p += n;"
  | .consume => "in->n -= n;"

private def renderCursor (ops : List (CursorOp k)) : String :=
  let (signature, result) := match k with
    | .span => ("bool rs_take(Reader *r, size_t n, RsSpan *out)", "true")
    | .byte => ("bool rs_byte(Reader *r, uint8_t *out)", "true")
    | .input => ("static const uint8_t *take(Input *in, size_t n)", "p")
  String.intercalate "\n" ([signature, "{"] ++ ops.map (fun op => "    " ++ op.render) ++
    ["    return " ++ result ++ ";", "}"])

def rsTakeC := renderCursor rsTake
def rsByteC := renderCursor rsByte
def zstdTakeC := renderCursor zstdTake

end RegScript.RestrictedC

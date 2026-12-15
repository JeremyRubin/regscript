import RegScript.FourHNativeBits

/-! Sticky errors in the native bit reader. Looking ahead never advances,
and an overrun marks the reader invalid without advancing its position. -/
namespace RegScript.FourHNative
open FourHWire (Cursor)

structure Reader where
  cursor : Cursor
  valid : Bool

private structure ReaderFormat where
  byteBits : Nat
  rounding : Nat
  finalWidth : Nat

private def readerFormat : ReaderFormat := ⟨8,7,8⟩

private def ReaderFormat.skipCpp (f : ReaderFormat) :=
  "void skip(unsigned int width) {\n    if (width > this->size * " ++ toString f.byteBits ++ " - this->position)\n        this->valid = false;\n    else\n        this->position += width;\n}"

private def ReaderFormat.finishedCpp (f : ReaderFormat) :=
  "bool finished() const {\n    return this->valid && (this->position + " ++ toString f.rounding ++ ") / " ++ toString f.byteBits ++ " == this->size && this->peek(" ++ toString f.finalWidth ++ ") == 0;\n}"

private def getCpp :=
  "unsigned int get(unsigned int width) {\n    const unsigned int value = this->peek(width);\n    this->skip(width);\n    return value;\n}"

set_option maxRecDepth 32768 in
theorem reader_source :
    fourHCpp! "Bits::skip" = readerFormat.skipCpp ∧
    fourHCpp! "Bits::get" = getCpp ∧
    fourHCpp! "Bits::finished" = readerFormat.finishedCpp := by decide +kernel

def Reader.skip (r : Reader) (n : Nat) : Reader :=
  let c := r.cursor
  if n > c.bytes.size * readerFormat.byteBits - c.bit then {r with valid := false}
  else {r with cursor := {c with bit := c.bit+n}}

def Reader.get (r : Reader) (n : Nat) := (peek r.cursor n, r.skip n)

def Reader.finished (r : Reader) : Bool :=
  r.valid && (r.cursor.bit+readerFormat.rounding)/readerFormat.byteBits == r.cursor.bytes.size &&
    peek r.cursor readerFormat.finalWidth == 0

def observeRead (r : Nat × Reader) : Option (Nat × Cursor) :=
  if r.2.valid then some (r.1,r.2.cursor) else none

/-- Project the concrete reader's sticky validity flag into the wire
parser's Option result. In particular a padded lookahead cannot make a
truncated field acceptable. -/
theorem get_eq (c : Cursor) (live : c.bit ≤ c.bytes.size*8) (n : Nat) (width : n ≤ 25) :
    observeRead ((Reader.mk c true).get n) = FourHWire.bits n c := by
  rw [bits_eq_peek _ width]
  by_cases fit : c.bit+n ≤ c.bytes.size*8
  · simp [Reader.get, Reader.skip, readerFormat, observeRead, fit,
      show ¬n > c.bytes.size*8-c.bit by omega]
  · simp [Reader.get, Reader.skip, readerFormat, observeRead, fit,
      show n > c.bytes.size*8-c.bit by omega]

theorem skip_valid (r : Reader) (n : Nat) (bad : r.valid = false) :
    (r.skip n).valid = false := by
  simp only [Reader.skip]
  split <;> simp [bad]

theorem skip_backed (r : Reader) (n : Nat) (live : r.cursor.bit ≤ r.cursor.bytes.size*8) :
    (r.skip n).cursor.bit ≤ (r.skip n).cursor.bytes.size*8 := by
  by_cases fail : n > r.cursor.bytes.size*8-r.cursor.bit
  all_goals simp [Reader.skip, readerFormat, fail] <;> omega

theorem reader_finished_eq (c : Cursor) (live : c.bit ≤ c.bytes.size*8) :
    (Reader.mk c true).finished = (FourHWire.padding.run' c).isSome := by
  rw [finished_eq c live]
  apply Bool.eq_iff_iff.mpr
  simp [Reader.finished, readerFormat]

/-- All size_t products and offsets in the bit reader fit even on a
32-bit host after physical admission. -/
theorem position_bounds {size pos width : Nat} (cap : size ≤ 4000000)
    (live : pos ≤ size*8) (w : width ≤ 25) :
    size*8 < 2^32 ∧ pos+7 < 2^32 ∧ pos+width < 2^32 ∧
    pos/8 ≤ size ∧ width < 32 := by omega

end RegScript.FourHNative

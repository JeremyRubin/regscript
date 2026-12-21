/-! A forward field first takes bytes until its low bits are available.
It then masks the result and consumes that many bits from the buffer. -/
namespace RegScript.RestrictedC

inductive FieldCount where
  | available | width

def FieldCount.eval (available width : Nat) : FieldCount → Nat
  | .available => available
  | .width => width

structure HeaderProgram where
  buffered : FieldCount
  required : FieldCount
  take : Nat
  appendAt : FieldCount
  increment : Nat
  maskBit : Nat
  maskShift : FieldCount
  subtract : Nat
  discard : FieldCount
  consume : FieldCount

def readField : HeaderProgram where
  buffered := .available
  required := .width
  take := 1
  appendAt := .available
  increment := 8
  maskBit := 1
  maskShift := .width
  subtract := 1
  discard := .width
  consume := .width

abbrev HeaderProgram.needsByte (p : HeaderProgram) (available width : Nat) : Prop :=
  p.buffered.eval available width < p.required.eval available width

def HeaderProgram.mask (p : HeaderProgram) (available width : Nat) :=
  (p.maskBit <<< p.maskShift.eval available width) - p.subtract

private def FieldCount.render : FieldCount → String
  | .available => "h->available"
  | .width => "width"

private def HeaderProgram.render (p : HeaderProgram) : String :=
  String.intercalate "\n" [
    "static bool read_field(Header *h, unsigned width, unsigned *value)",
    "{",
    s!"    while ({p.buffered.render} < {p.required.render}) " ++ "{",
    s!"        const uint8_t *next = take(&h->in, {p.take});",
    "        if (!next) return false;",
    s!"        h->bits |= (unsigned)*next << {p.appendAt.render};",
    s!"        h->available += {p.increment};",
    "    }",
    s!"    *value = h->bits & (({p.maskBit}u << {p.maskShift.render}) - {p.subtract});",
    s!"    h->bits >>= {p.discard.render};",
    s!"    h->available -= {p.consume.render};",
    "    return true;",
    "}"]

def readFieldC := readField.render

end RegScript.RestrictedC

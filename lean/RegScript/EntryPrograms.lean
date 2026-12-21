/-! Compact Zstd prefix and exported entry points. The tag selects
a load and its minimum legal value. The same load fixes the number
of bytes to take before invoking the word reader. -/
namespace RegScript.RestrictedC

inductive PrefixLoad where | le16 | le32

def PrefixLoad.bytes : PrefixLoad → Nat
  | .le16 => 2
  | .le32 => 4

private def PrefixLoad.name : PrefixLoad → String
  | .le16 => "le16"
  | .le32 => "le32"

structure ExtendedSize where
  load : PrefixLoad
  minimum : Nat

structure PrefixProgram where
  marker : Nat
  forbidden : Nat
  short : ExtendedSize
  long : ExtendedSize
  fieldBits : Nat
  byteBits : Nat

def prefixProgram : PrefixProgram where
  marker := 253
  forbidden := 255
  short := ⟨.le16, 253⟩
  long := ⟨.le32, 65536⟩
  fieldBits := 6
  byteBits := 8

def pageCount (size page : Nat) := (size + page - 1) / page

def PrefixProgram.tapeBits (p : PrefixProgram) (size slots page : Nat) :=
  if slots * page < size then p.fieldBits * (pageCount size page - slots) else 0

def PrefixProgram.tapeBytes (p : PrefixProgram) (bits : Nat) :=
  (bits + (p.byteBits - 1)) / p.byteBits

private def PrefixProgram.render (p : PrefixProgram) : String :=
  let tag := s!"*tag == {p.marker}"
  let a := p.short
  let b := p.long
  String.intercalate "\n" [
    "static unsigned read_prefix(Input *in, const uint8_t **tape)",
    "{",
    "    if (!in->p || in->n >= MAX_BYTES) return 0;",
    "    const uint8_t *tag = take(in, 1);",
    s!"    if (!tag || !*tag || *tag == {p.forbidden}) return 0;",
    "    unsigned size = *tag;",
    s!"    if (*tag >= {p.marker}) " ++ "{",
    s!"        const uint8_t *p = take(in, {tag} ? {a.load.bytes} : {b.load.bytes});",
    "        if (!p) return 0;",
    s!"        size = {tag} ? {a.load.name}(p) : {b.load.name}(p);",
    s!"        if (size < ({tag} ? {a.minimum}u : {b.minimum}u) || size > MAX_BYTES) return 0;",
    "    }",
    "    *tape = NULL;",
    "    if (size > SLOTS * PAGE) {",
    s!"        unsigned bits = {p.fieldBits} * ((size + PAGE - 1) / PAGE - SLOTS);",
    s!"        *tape = take(in, (bits + {p.byteBits - 1}) / {p.byteBits});",
    s!"        if (!*tape || (bits % {p.byteBits} && ((*tape)[bits / {p.byteBits}] >> (bits % {p.byteBits})))) return 0;",
    "    }",
    "    if (!in->n || (!*tape && in->n > size)) return 0;",
    "    return size;",
    "}"]

def readPrefixC := prefixProgram.render

inductive SizeCheck where
  | parsed | destination
  | both (first second : SizeCheck)

def sizeQuery : SizeCheck := .both .parsed .destination

def SizeCheck.accept (parsed hasSize : Bool) : SizeCheck → Bool
  | .parsed => parsed
  | .destination => hasSize
  | .both a b => a.accept parsed hasSize && b.accept parsed hasSize

private def SizeCheck.reject : SizeCheck → String
  | .parsed => "!size"
  | .destination => "!decoded_size"
  | .both a b => a.reject ++ " || " ++ b.reject

def z16SizeC := String.intercalate "\n" [
  "bool z16_size(const uint8_t *body, size_t body_size, size_t *decoded_size)",
  "{",
  "    Input in = {body, body_size};",
  "    const uint8_t *tape;",
  "    unsigned size = read_prefix(&in, &tape);",
  s!"    if ({sizeQuery.reject}) return false;",
  "    *decoded_size = size;",
  "    return true;",
  "}"]

inductive OutputKind where | resident | visit | plan

inductive DecodeCheck where
  | whole | extended | fits | table
  | both (first second : DecodeCheck)

structure EntryProgram where
  output : OutputKind
  check : DecodeCheck

def wholeEntry : EntryProgram := ⟨.resident, .whole⟩
def visitEntry : EntryProgram := ⟨.visit, .both .extended .fits⟩
def planEntry : EntryProgram := ⟨.plan, .both (.both .table .extended) .fits⟩

def DecodeCheck.accept (resident maximum size : Nat) (table : Bool) : DecodeCheck → Bool
  | .whole => decide (size ≤ resident)
  | .extended => decide (resident < size)
  | .fits => decide (size ≤ maximum)
  | .table => table
  | .both a b => a.accept resident maximum size table && b.accept resident maximum size table

private def DecodeCheck.reject : DecodeCheck → String
  | .whole => "decoded_size > SLOTS * PAGE"
  | .extended => "decoded_size <= SLOTS * PAGE"
  | .fits => "decoded_size > MAX_BYTES"
  | .table => "!last_use"
  | .both a b => a.reject ++ " || " ++ b.reject

private def EntryProgram.render (p : EntryProgram) : String :=
  let (name, tail, fields, init) := match p.output with
    | .resident =>
      ("z16_decode", "                uint8_t *output, size_t decoded_size)",
       ".base = output, .size = (unsigned)decoded_size", [])
    | .visit =>
      ("z16_decode_p2", "                   uint8_t *slots, size_t decoded_size, Z16Page visit, void *arg)",
       ".base = slots, .size = (unsigned)decoded_size, .visit = visit, .arg = arg", [])
    | .plan =>
      ("z16_plan", "              uint8_t *slots, size_t decoded_size, uint16_t *last_use)",
       ".base = slots, .size = (unsigned)decoded_size, .last_use = last_use",
       ["    for (unsigned i = 0; i < (out.size + PAGE - 1) / PAGE; ++i) last_use[i] = (uint16_t)i;"])
  String.intercalate "\n" ([
    s!"bool {name}(Z16Workspace *work, const uint8_t *body, size_t body_size,",
    tail, "{",
    s!"    if ({p.check.reject}) return false;",
    "    Output out = {" ++ fields ++ "};"] ++ init ++ [
    "    return decode(work, (Input){body, body_size}, &out);",
    "}"])

def z16DecodeC := wholeEntry.render
def z16DecodeP2C := visitEntry.render
def z16PlanC := planEntry.render

end RegScript.RestrictedC

/-! The block decoder has three wire orders. FSE tables, initial states,
extra bits and next states all use the same alphabet identifiers. The
order of the reads matters because field consumes a shared word. -/
namespace RegScript.Zstd

def llDefault : List Int :=
  [4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1, -1, -1, -1, -1]

def ofDefault : List Int :=
  [1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1]

def mlDefault : List Int :=
  [1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1]

def llBits : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
   1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def mlBits : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1,
   2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def llBase : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
   12, 13, 14, 15, 16, 18, 20, 22, 24, 28, 32, 40,
   48, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]

def mlBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
   31, 32, 33, 34, 35, 37, 39, 41, 43, 47, 51, 59, 67, 83,
   99, 131, 259, 515, 1027, 2051, 4099, 8195, 16387, 32771, 65539]

end RegScript.Zstd

namespace RegScript.RestrictedC

open Zstd

private def tableC {α : Type} [ToString α] (ty name : String) (cols : Nat) (xs : List α) : String :=
  let rows := (xs.length + cols - 1) / cols
  let strings := (xs.map toString).toArray
  let column := fun j => (List.range rows).foldl (fun n i =>
    let k := i * cols + j
    let width := (strings[k]?.getD "").length
    max n (if k + 1 = xs.length then width - 1 else width)) 0
  let lines := (List.range rows).map fun i =>
    let cells := (List.range (min cols (xs.length - i * cols))).map fun j =>
      let v := strings[i * cols + j]?.getD ""
      let pad := if j = 0 then 0 else column (j-1) - (strings[i * cols + j - 1]?.getD "").length
      String.ofList (List.replicate pad ' ') ++ v
    "    " ++ String.intercalate ", " cells
  s!"static const {ty} {name}[{xs.length}] = " ++ "{\n" ++ String.intercalate ",\n" lines ++ "};"

def sequenceArraysC := String.intercalate "\n" [
  tableC "int16_t" "LL_DEFAULT" 18 llDefault,
  tableC "int16_t" "OF_DEFAULT" 15 ofDefault,
  tableC "int16_t" "ML_DEFAULT" 18 mlDefault, "",
  tableC "uint32_t" "LL_BASE" 12 llBase, tableC "uint8_t" "LL_BITS" 18 llBits, "",
  tableC "uint32_t" "ML_BASE" 14 mlBase, tableC "uint8_t" "ML_BITS" 18 mlBits]

inductive SeqCode where | ll | off | ml

def SeqCode.distribution : SeqCode → List Int
  | .ll => llDefault
  | .off => ofDefault
  | .ml => mlDefault

structure SeqAlphabet where
  code : SeqCode
  symbols : Nat
  maxLog : Nat
  defaultLog : Nat
  shift : Nat

structure TableProgram where
  ll : SeqAlphabet
  off : SeqAlphabet
  ml : SeqAlphabet
  reuse : Nat
  custom : Nat
  single : Nat

def tableProgram : TableProgram where
  ll := ⟨.ll, llBits.length, 9, 6, 6⟩
  off := ⟨.off, 32, 8, 5, 4⟩
  ml := ⟨.ml, mlBits.length, 9, 6, 2⟩
  reuse := 3
  custom := 2
  single := 1

inductive SeqMode where | reuse | custom | single | predefined

def TableProgram.select (p : TableProgram) (mode : Nat) :=
  if mode = p.reuse then SeqMode.reuse
  else if mode = p.custom then .custom
  else if mode = p.single then .single
  else .predefined

private def TableProgram.render (p : TableProgram) : String :=
  let values := fun (f : SeqAlphabet → Nat) =>
    "{" ++ s!"{f p.ll}, {f p.off}, {f p.ml}" ++ "};"
  let name := fun (a : SeqAlphabet) => match a.code with
    | .ll => "LL_DEFAULT" | .off => "OF_DEFAULT" | .ml => "ML_DEFAULT"
  String.intercalate "\n" [
    "static bool sequence_table(Frame *f, Input *in, Z16Entry *table, unsigned type, unsigned mode)",
    "{",
    "    static const unsigned alphabet[] = " ++ values (·.symbols),
    "    static const unsigned max_log[] = " ++ values (·.maxLog),
    "    static const unsigned default_log[] = " ++ values (·.defaultLog),
    "    static const unsigned sizes[] = " ++ values (·.code.distribution.length),
    "    static const int16_t *const defaults[] = {" ++ s!"{name p.ll}, {name p.off}, {name p.ml}" ++ "};",
    "    unsigned *log = &f->log[type];",
    s!"    if (mode == {p.reuse}) return f->have_sequences;",
    s!"    if (mode == {p.custom}) return read_fse(in, table, log, max_log[type], alphabet[type]);",
    s!"    if (mode == {p.single}) " ++ "{",
    "        const uint8_t *symbol = take(in, 1);",
    "        if (!symbol || *symbol >= alphabet[type]) return false;",
    "        table[0] = (Z16Entry){0, *symbol, 0};",
    "        *log = 0;",
    "    } else {",
    "        *log = default_log[type];",
    "        build_fse(table, *log, defaults[type], sizes[type]);",
    "    }",
    "    return true;",
    "}"]

def sequenceTableC := tableProgram.render

/-- Map widths into wire order before reading and map the results back
into LL/OF/ML order before indexing the next state. -/
inductive SeqOrder where | llOfMl | ofMlLl | llMlOf

def SeqOrder.arrange {α : Type} (order : SeqOrder) (l o m : α) : α × α × α :=
  match order with
  | .llOfMl => (l, o, m)
  | .ofMlLl => (o, m, l)
  | .llMlOf => (l, m, o)

def SeqOrder.restore {α : Type} (order : SeqOrder) (x y z : α) : α × α × α :=
  match order with
  | .llOfMl => (x, y, z)
  | .ofMlLl => (z, x, y)
  | .llMlOf => (x, z, y)

theorem SeqOrder.inverse {α : Type} (o : SeqOrder) (l off m : α) :
    let (a, b, c) := o.arrange l off m
    o.restore a b c = (l, off, m) := by cases o <;> rfl

def SeqOrder.list {α : Type} (order : SeqOrder) (l o m : α) : List α :=
  let (a, b, c) := order.arrange l o m
  [a, b, c]

structure SequenceProgram where
  firstExtended : Nat
  longCount : Nat
  bias : Nat
  countShift : Nat
  minMatch : Nat
  modeMask : Nat
  maxOffsetBits : Nat
  wordBits : Nat
  initial : SeqOrder
  extra : SeqOrder
  transition : SeqOrder

def sequenceProgram : SequenceProgram where
  firstExtended := 128
  longCount := 255
  bias := 0x7f00
  countShift := 8
  minMatch := 3
  modeMask := 3
  maxOffsetBits := 17
  wordBits := 57
  initial := .llOfMl
  extra := .ofMlLl
  transition := .llMlOf

def SequenceProgram.extraBytes (p : SequenceProgram) (head : Nat) :=
  if head = p.longCount then 2 else 1

def SequenceProgram.extend (p : SequenceProgram) (head next : Nat) :=
  if head = p.longCount then p.bias + next else ((head - p.firstExtended) <<< p.countShift) + next

def SequenceProgram.modes (p : SequenceProgram) (t : TableProgram) (modes : Nat) :=
  (modes >>> t.ll.shift, (modes >>> t.off.shift) &&& p.modeMask, (modes >>> t.ml.shift) &&& p.modeMask)

private def SequenceProgram.render (p : SequenceProgram) (t : TableProgram) : String :=
  let high := s!"count == {p.longCount}"
  let bias := (String.ofList (Nat.toDigits 16 p.bias)).toLower
  let start := String.intercalate " + " (p.initial.list "f->log[LL]" "f->log[OF]" "f->log[ML]")
  let used := String.intercalate " + " (p.extra.list "LL_BITS[l.symbol]" "o.symbol" "ML_BITS[m.symbol]")
  let step := String.intercalate " + " (p.transition.list "l.bits" "o.bits" "m.bits")
  String.intercalate "\n" ([
    "static bool compressed_block(Frame *f, Input in, Output *out, unsigned limit)",
    "{",
    "    Literals lit;",
    "    if (!read_literals(f, &in, limit, &lit)) return false;",
    "    const uint8_t *head = take(&in, 1);",
    "    if (!head) return false;",
    "    if (!*head) return !in.n && lit.left && emit_literals(f, out, &lit, lit.left);",
    "",
    "    /* The three-byte form starts at 32,512 sequences. Only a resident",
    "     * block can fit that many matches of at least three bytes each. */",
    "    unsigned count = *head;",
    s!"    if (count >= {p.firstExtended}) " ++ "{",
    s!"        const uint8_t *next = take(&in, {high} ? 2 : 1);",
    "        if (!next) return false;",
    s!"        count = {high} ? 0x{bias}u + le16(next) : ((count - {p.firstExtended}) << {p.countShift}) + *next;",
    "    }",
    "    unsigned room = limit - lit.left;",
    s!"    if (!count || count > room / {p.minMatch}) return false;",
    "",
    "    Z16Workspace *w = f->work;",
    "    const uint8_t *modes = take(&in, 1);",
    s!"    if (!modes || (*modes & {p.modeMask}) ||",
    s!"        !sequence_table(f, &in, w->lengths, LL, *modes >> {t.ll.shift}) ||",
    s!"        !sequence_table(f, &in, w->offsets, OF, (*modes >> {t.off.shift}) & {p.modeMask}) ||",
    s!"        !sequence_table(f, &in, w->matches, ML, (*modes >> {t.ml.shift}) & {p.modeMask})) return false;",
    "    f->have_sequences = true;",
    "    Bits b;",
    s!"    unsigned start = {start};",
    "    if (!start_bits(&b, in) || start > b.left) return false;",
    "    uint64_t word = look(&b);"] ++ p.initial.list
    "    unsigned ll = field(&word, f->log[LL]);"
    "    unsigned of = field(&word, f->log[OF]);"
    "    unsigned ml = field(&word, f->log[ML]);" ++ [
    "    b.left -= start;",
    "",
    "    /* Execute immediately. No array of decoded sequences is needed. */",
    "    while (count--) {",
    "        Z16Entry l = w->lengths[ll], o = w->offsets[of], m = w->matches[ml];",
    "        /* The last three bytes can copy from byte zero. The encoded",
    "         * offset then reaches (128 KiB - 3) + 3 = 2^17. */",
    s!"        if (o.symbol > {p.maxOffsetBits}) return false;",
    "        word = look(&b);"] ++ p.extra.list
    "        unsigned length = LL_BASE[l.symbol] + field(&word, LL_BITS[l.symbol]);"
    "        unsigned offset = (1u << o.symbol) + field(&word, o.symbol);"
    "        unsigned match = ML_BASE[m.symbol] + field(&word, ML_BITS[m.symbol]);" ++ [
    s!"        unsigned used = {used};",
    "        if (used > b.left || length > lit.left || match > room) return false;",
    "        b.left -= used;",
    "        room -= match;",
    "        if (count) {",
    s!"            unsigned step = {step};",
    "            if (step > b.left) return false;",
    s!"            if (used + step > {p.wordBits}) word = look(&b);"] ++ p.transition.list
    "            ll = l.base + field(&word, l.bits);"
    "            of = o.base + field(&word, o.bits);"
    "            ml = m.base + field(&word, m.bits);" ++ [
    "            b.left -= step;",
    "        }",
    "        unsigned distance = resolve_offset(offset, !length, f->recent);",
    "        /* A sequence entirely inside the current page can use the same",
    "         * contiguous copy as a resident program. At offset zero the new",
    "         * slot must be installed first, even if all its reads are local. */",
    "        unsigned here = out->tape ? out->pos % PAGE : out->pos;",
    "        if (!out->tape || (here && here + length + match <= PAGE && distance <= here + length)) {",
    "            uint8_t *dst = (out->tape ? out->current : out->base) + here;",
    "            if (!distance || distance > here + length) return false;",
    "            if (length && !copy_literals(f, &lit, dst, length)) return false;",
    "            copy_match(dst + length, dst + length - distance, distance, match);",
    "            advance(out, length + match);",
    "        } else {",
    "            if (length && !emit_literals(f, out, &lit, length)) return false;",
    "            if (!emit_paged_match(out, distance, match)) return false;",
    "        }",
    "    }",
    "    return b.left == 0 && emit_literals(f, out, &lit, lit.left);",
    "}"])

def compressedBlockC := sequenceProgram.render tableProgram

structure BlockProgram where
  recent : Nat × Nat × Nat
  bytesPerBlock : Nat
  headerBytes : Nat
  tagShift : Nat
  tagMask : Nat
  sizeShift : Nat
  invalid : Nat
  repeatByte : Nat
  compressed : Nat
  finalMask : Nat

def blockProgram : BlockProgram where
  recent := (1, 4, 8)
  bytesPerBlock := 1024
  headerBytes := 3
  tagShift := 1
  tagMask := 3
  sizeShift := 3
  invalid := 3
  repeatByte := 1
  compressed := 2
  finalMask := 1

def BlockProgram.budget (p : BlockProgram) (size : Nat) := 1 + size / p.bytesPerBlock

def BlockProgram.fields (p : BlockProgram) (h : Nat) :=
  (h &&& p.finalMask == p.finalMask, (h >>> p.tagShift) &&& p.tagMask, h >>> p.sizeShift)

def BlockProgram.bytes (p : BlockProgram) (kind n : Nat) :=
  if kind = p.repeatByte then 1 else n

private def BlockProgram.render (p : BlockProgram) : String :=
  let (a, b, c) := p.recent
  String.intercalate "\n" [
    "static bool decode(Z16Workspace *work, Input in, Output *out)",
    "{",
    "    if (!work || !out->base || !out->size || read_prefix(&in, &out->tape) != out->size)",
    "        return false;",
    "    Frame frame = {.work = work, .recent = {" ++ s!"{a}, {b}, {c}" ++ "}};",
    "    /* A resident item ends with exactly one compressed block's contents.",
    "     * Its kind, byte length and final flag are all implicit. */",
    "    if (!out->tape)",
    "        return compressed_block(&frame, in, out, out->size) && out->pos == out->size;",
    "",
    "    /* Bound entropy table rebuilds even if the stream splits the output",
    "     * into many tiny blocks. */",
    s!"    unsigned blocks = 1 + out->size / {p.bytesPerBlock};",
    "    while (blocks--) {",
    s!"        const uint8_t *p = take(&in, {p.headerBytes});",
    "        if (!p) return false;",
    "        unsigned header = le16(p) | ((unsigned)p[2] << 16);",
    s!"        unsigned kind = (header >> {p.tagShift}) & {p.tagMask};",
    s!"        unsigned size = header >> {p.sizeShift};",
    s!"        if (kind == {p.invalid} || !size || size > P2_WINDOW) return false;",
    s!"        const uint8_t *payload = take(&in, kind == {p.repeatByte} ? 1 : size);",
    "        if (!payload) return false;",
    "        unsigned limit = smaller(P2_WINDOW, out->size - out->pos);",
    s!"        if (kind == {p.compressed}) " ++ "{",
    "            if (!compressed_block(&frame, (Input){payload, size}, out, limit)) return false;",
    "        } else {",
    "            Literals lit = {.plain = payload, .kind = kind, .left = size};",
    "            if (size > limit || !emit_literals(&frame, out, &lit, size)) return false;",
    "        }",
    s!"        if (header & {p.finalMask}) return !in.n && out->pos == out->size;",
    "    }",
    "    return false;",
    "}"]

def decodeC := blockProgram.render

end RegScript.RestrictedC

import RegScript.EntropyPrograms

/-! The literal header chooses raw, repeated, new table, or reused table.
Only the first three stream lengths are present in the jump table. -/
namespace RegScript.RestrictedC

structure LiteralProgram where
  kindBits : Nat
  formatBits : Nat
  repeated : Nat
  fresh : Nat
  shortShift : Nat
  rawBias : Nat
  rawScale : Nat
  wideAt : Nat
  shortBytes : Nat
  wideBias : Nat
  streams : Nat
  jumpWidth : Nat

def zstdLiteralProgram : LiteralProgram where
  kindBits := 2
  formatBits := 2
  repeated := 1
  fresh := 2
  shortShift := 3
  rawBias := 3
  rawScale := 2
  wideAt := 2
  shortBytes := 3
  wideBias := 2
  streams := 4
  jumpWidth := 2

def LiteralProgram.kindMask (p : LiteralProgram) := 2 ^ p.kindBits - 1
def LiteralProgram.formatMask (p : LiteralProgram) := 2 ^ p.formatBits - 1
def LiteralProgram.headerBits (p : LiteralProgram) := p.kindBits + p.formatBits
def LiteralProgram.highShift (p : LiteralProgram) := 16 - p.headerBits
def LiteralProgram.jumps (p : LiteralProgram) := p.streams - 1
def LiteralProgram.jumpBytes (p : LiteralProgram) := p.jumps * p.jumpWidth

def LiteralProgram.rawBytes (p : LiteralProgram) (format : Nat) :=
  if format &&& 1 = 0 then 1 else (format + p.rawBias) / p.rawScale

def LiteralProgram.compressedBytes (p : LiteralProgram) (format : Nat) :=
  if format < p.wideAt then p.shortBytes else format + p.wideBias

def LiteralProgram.halfHeader (p : LiteralProgram) := p.headerBits / 2

def LiteralProgram.sizeWidth (p : LiteralProgram) (bytes : Nat) :=
  4 * bytes - p.halfHeader

def LiteralProgram.segment (p : LiteralProgram) (count : Nat) :=
  (count + p.jumps) / p.streams

structure LiteralCopy where
  chunk : Nat
  wordBits : Nat

def copyProgram : LiteralCopy := ⟨5, 64⟩

def LiteralCopy.index (p : LiteralCopy) (word used log : Nat) :=
  ((word <<< used) % 2^p.wordBits) >>> (p.wordBits - log)

def readLiteralsC :=
  let p := zstdLiteralProgram
  String.intercalate "\n" [
    "static bool read_literals(Frame *f, Input *in, unsigned limit, Literals *lit)",
    "{",
    "    if (!in->n) return false;",
    s!"    unsigned format = (in->p[0] >> {p.kindBits}) & {p.formatMask};",
    s!"    lit->kind = in->p[0] & {p.kindMask};",
    s!"    if (lit->kind <= {p.repeated})" ++ " {",
    s!"        unsigned bytes = (format & 1) ? (format + {p.rawBias}) / {p.rawScale} : 1;",
    "        const uint8_t *p = take(in, bytes);",
    "        if (!p) return false;",
    s!"        lit->left = bytes == 1 ? p[0] >> {p.shortShift} : le16(p) >> {p.headerBits};",
    s!"        if (bytes == 3) lit->left |= (unsigned)p[2] << {p.highShift};",
    "        if (lit->left > limit) return false;",
    "        lit->plain = take(in, lit->kind ? 1 : lit->left);",
    "        return lit->plain != NULL;",
    "    }",
    "",
    s!"    unsigned bytes = format < {p.wideAt} ? {p.shortBytes} : format + {p.wideBias};",
    s!"    unsigned width = 4 * bytes - {p.halfHeader};",
    "    const uint8_t *p = take(in, bytes);",
    "    if (!p) return false;",
    "    uint64_t sizes = le16(p) | ((uint64_t)p[2] << 16);",
    "    if (bytes >= 4) sizes |= (uint64_t)p[3] << 24;",
    "    if (bytes == 5) sizes |= (uint64_t)p[4] << 32;",
    s!"    lit->left = (unsigned)(sizes >> {p.headerBits}) & ((1u << width) - 1);",
    "    if (!lit->left || lit->left > limit) return false;",
    s!"    size_t size = sizes >> (width + {p.headerBits});",
    "    Input payload = {take(in, size), size};",
    "    if (!payload.p) return false;",
    s!"    if (lit->kind == {p.fresh} && !read_huffman(&payload, f->work->huffman, &f->huff_log)) return false;",
    "    if (!f->huff_log) return false;",
    "",
    "    lit->stream = 0;",
    "    if (!format) {",
    "        lit->available = lit->segment = lit->left;",
    "        return start_bits(lit->streams, payload);",
    "    }",
    s!"    const uint8_t *jump = take(&payload, {p.jumpBytes});",
    s!"    if (!jump || lit->left < {p.jumpBytes}) return false;",
    s!"    lit->available = lit->segment = (lit->left + {p.jumps}) / {p.streams};",
    s!"    for (unsigned i = 0; i < {p.jumps}; ++i)" ++ " {",
    s!"        unsigned n = le16(jump + {p.jumpWidth} * i);",
    "        Input part = {take(&payload, n), n};",
    "        if (!part.p || !start_bits(&lit->streams[i], part)) return false;",
    "    }",
    s!"    return start_bits(&lit->streams[{p.jumps}], payload) &&",
    s!"           (lit->left > {p.jumps} * lit->segment || !lit->streams[{p.jumps}].left);",
    "}"]

def copyLiteralsC :=
  let p := copyProgram
  String.intercalate "\n" [
    "Z16_INLINE bool copy_literals(const Frame *f, Literals *lit, uint8_t *dst, unsigned n)",
    "{",
    "    if (lit->kind == 0) {",
    "        if (n == 1) *dst = *lit->plain;",
    "        else memcpy(dst, lit->plain, n);",
    "        lit->plain += n;",
    "        lit->left -= n;",
    "    }" ++ s!" else if (lit->kind == {zstdLiteralProgram.repeated})" ++ " {",
    "        memset(dst, *lit->plain, n);",
    "        lit->left -= n;",
    "    } else {",
    "        while (n) {",
    "            Bits *b = &lit->streams[lit->stream];",
    "            unsigned count = smaller(n, lit->available);",
    "            lit->available -= count;",
    "            lit->left -= count;",
    "            n -= count;",
    "            while (count) {",
    "                uint64_t word = look(b);",
    "                /* Five codes consume at most 55 of the 57 usable bits. */",
    s!"                unsigned used = 0, chunk = smaller({p.chunk}, count);",
    "                count -= chunk;",
    "                while (chunk--) {",
    s!"                    uint16_t entry = f->work->huffman[word >> ({p.wordBits} - f->huff_log)];",
    s!"                    *dst++ = (uint8_t)(entry >> {huffmanProgram.symbolShift});",
    s!"                    unsigned width = entry & {huffmanProgram.widthMask};",
    "                    word <<= width;",
    "                    used += width;",
    "                }",
    "                if (used > b->left) return false;",
    "                b->left -= used;",
    "            }",
    "            if (!lit->available) {",
    "                if (b->left) return false;",
    "                ++lit->stream;",
    "                lit->available = smaller(lit->segment, lit->left);",
    "            }",
    "        }",
    "    }",
    "    return true;",
    "}"]

end RegScript.RestrictedC

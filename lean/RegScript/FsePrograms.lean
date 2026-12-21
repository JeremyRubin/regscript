import Std

/-! Count decoding and state placement in the compact FSE tables.
The reader asks for fields through a cursor supplied by its caller.
The builder's walk counts the final advance past the last write. -/
namespace RegScript.RestrictedC

structure FseBuilder where
  capacity : Nat
  rare : Nat
  initial : Nat
  firstShift : Nat
  secondShift : Nat
  increment : Nat
  maskBias : Nat

def buildProgram : FseBuilder where
  capacity := 53
  rare := 1
  initial := 0
  firstShift := 1
  secondShift := 3
  increment := 3
  maskBias := 1

def FseBuilder.counter (p : FseBuilder) (frequency : Int) :=
  if frequency < 0 then p.rare else frequency.toNat

def FseBuilder.advance (p : FseBuilder) (size pos : Nat) :=
  let step := (size >>> p.firstShift) + (size >>> p.secondShift) + p.increment
  (pos + step) &&& (size - p.maskBias)

def FseBuilder.walk (p : FseBuilder) (size high pos left : Nat) : Nat → Option (List Nat)
  | 0 => if pos < high ∧ left = 0 then some [] else none
  | fuel+1 =>
    if pos ≥ high then p.walk size high (p.advance size pos) left fuel
    else if left = 0 then some []
    else (p.walk size high (p.advance size pos) (left - 1) fuel).map (pos :: ·)

def FseBuilder.fill (p : FseBuilder) (log positive rare : Nat) :=
  let size := 1 <<< log
  if positive = 0 then some [] else p.walk size (size - rare) p.initial positive size

structure FseReader where
  logBits : Nat
  logBias : Nat
  widthBias : Nat
  scale : Nat
  thresholdBias : Nat
  extraBits : Nat
  countBias : Nat
  rareDebit : Nat
  skipBits : Nat
  more : Nat
  minLive : Nat

def readProgram : FseReader where
  logBits := 4
  logBias := 5
  widthBias := 1
  scale := 2
  thresholdBias := 2
  extraBits := 1
  countBias := 1
  rareDebit := 1
  skipBits := 2
  more := 3
  minLive := 2

def FseReader.width (p : FseReader) (remaining : Nat) := (remaining + p.widthBias).log2

def FseReader.threshold (p : FseReader) (remaining width : Nat) :=
  (p.scale <<< width) - remaining - p.thresholdBias

def FseReader.debit (p : FseReader) (value : Nat) :=
  if value = 0 then p.rareDebit else value - p.countBias

def FseReader.count (p : FseReader) (read : Nat → Nat → Option (Nat × Nat))
    (pos remaining : Nat) : Option (Nat × Nat) := do
  let width := p.width remaining
  let threshold := p.threshold remaining width
  let (value, next) ← read pos width
  if value ≥ threshold then
    let (extra, stop) ← read next p.extraBits
    return (if extra ≠ 0 then value + ((1 <<< width) - threshold) else value, stop)
  return (value, next)

def FseReader.skip (p : FseReader) (read : Nat → Nat → Option (Nat × Nat))
    (pos count alphabet : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel + 1 => do
    let (skip, next) ← read pos p.skipBits
    guard (count + skip < alphabet)
    if skip = p.more then
      let (n, stop) ← p.skip read next (count + skip) alphabet fuel
      return (skip + n, stop)
    return (skip, next)

def buildFseC :=
  let p := buildProgram
  String.intercalate "\n" [
    "static void build_fse(Z16Entry *table, unsigned log, const int16_t *freq, unsigned count)",
    "{",
    "    const unsigned size = 1u << log;",
    s!"    unsigned high = size, pos = {p.initial};",
    s!"    uint16_t next[{p.capacity}];",
    "    for (unsigned s = 0; s < count; ++s) {",
    s!"        if (freq[s] == -{p.rare}) table[--high].symbol = (uint8_t)s;",
    s!"        next[s] = freq[s] < 0 ? {p.rare} : (uint16_t)freq[s];",
    "    }",
    s!"    const unsigned step = (size >> {p.firstShift}) + (size >> {p.secondShift}) + {p.increment};",
    "    for (unsigned s = 0; s < count; ++s) {",
    "        for (int i = 0; i < freq[s]; ++i) {",
    "            table[pos].symbol = (uint8_t)s;",
    "            do {",
    s!"                pos = (pos + step) & (size - {p.maskBias});",
    "            } while (pos >= high);",
    "        }",
    "    }",
    "    for (unsigned i = 0; i < size; ++i) {",
    "        unsigned state = next[table[i].symbol]++;",
    "        unsigned bits = log - floor_log2(state);",
    "        table[i].bits = (uint8_t)bits;",
    "        table[i].base = (uint16_t)((state << bits) - size);",
    "    }",
    "}"]

def readFseC :=
  let p := readProgram
  String.intercalate "\n" [
    "static bool read_fse(Input *in, Z16Entry *table, unsigned *log,",
    "                     unsigned max_log, unsigned alphabet)",
    "{",
    "    Header h = {*in, 0, 0};",
    "    unsigned low;",
    s!"    if (!read_field(&h, {p.logBits}, &low) || low + {p.logBias} > max_log) return false;",
    s!"    *log = low + {p.logBias};",
    "    unsigned remaining = 1u << *log;",
    s!"    int16_t freq[{buildProgram.capacity}] = " ++ "{0};",
    "    unsigned count = 0, nonzero = 0;",
    "    while (remaining) {",
    "        if (count >= alphabet) return false;",
    "        /* Values below the threshold use one fewer bit. */",
    s!"        unsigned width = floor_log2(remaining + {p.widthBias});",
    s!"        unsigned threshold = ({p.scale}u << width) - remaining - {p.thresholdBias};",
    "        unsigned value;",
    "        if (!read_field(&h, width, &value)) return false;",
    "        if (value >= threshold) {",
    "            unsigned extra;",
    s!"            if (!read_field(&h, {p.extraBits}, &extra)) return false;",
    "            if (extra) value += (1u << width) - threshold;",
    "        }",
    s!"        freq[count++] = (int16_t)((int)value - {p.countBias});",
    s!"        if (value != {p.countBias}) " ++ "{",
    s!"            remaining -= value ? value - {p.countBias} : {p.rareDebit};",
    "            ++nonzero;",
    "        } else {",
    "            unsigned skip;",
    "            do {",
    s!"                if (!read_field(&h, {p.skipBits}, &skip)) return false;",
    "                count += skip;",
    "                if (count >= alphabet) return false;",
    "            } while (skip == " ++ toString p.more ++ ");",
    "        }",
    "    }",
    s!"    if (nonzero < {p.minLive}) return false;",
    "    *in = h.in;",
    "    build_fse(table, *log, freq, count);",
    "    return true;",
    "}"]

end RegScript.RestrictedC

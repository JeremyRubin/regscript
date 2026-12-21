import Std

/-! Huffman table construction from either nibbles or interleaved FSE
weights. Reserve room for the other state and the omitted last symbol. -/
namespace RegScript.RestrictedC

structure WeightProgram where
  capacity : Nat
  maxLog : Nat
  alphabet : Nat
  states : Nat

def weightsProgram : WeightProgram := ⟨256, 6, 12, 2⟩

def WeightProgram.tableSize (p : WeightProgram) := 2 ^ p.maxLog
def WeightProgram.rounds (p : WeightProgram) := p.capacity - p.states
def WeightProgram.initialBits (p : WeightProgram) (log : Nat) := p.states * log

structure HuffmanProgram where
  directAt : Nat
  perByte : Nat
  weightBits : Nat
  maxWeight : Nat
  minRank : Nat
  symbolShift : Nat

def huffmanProgram : HuffmanProgram := ⟨128, 2, 4, 11, 2, 8⟩

def HuffmanProgram.bias (p : HuffmanProgram) := p.directAt - 1
def HuffmanProgram.rankCount (p : HuffmanProgram) := p.maxWeight + 1
def HuffmanProgram.limit (p : HuffmanProgram) := 2 ^ p.maxWeight
def HuffmanProgram.weightMask (p : HuffmanProgram) := 2 ^ p.weightBits - 1
def HuffmanProgram.widthMask (p : HuffmanProgram) := 2 ^ p.symbolShift - 1

def HuffmanProgram.directBytes (p : HuffmanProgram) (count : Nat) :=
  (count + 1) / p.perByte

def HuffmanProgram.directWeight (p : HuffmanProgram) (byte : Nat → Nat) (i : Nat) :=
  let b := byte (i / p.perByte)
  if i &&& 1 = 0 then b >>> p.weightBits else b &&& p.weightMask

def HuffmanProgram.pack (p : HuffmanProgram) (symbol bits : UInt8) : UInt16 :=
  (symbol.toUInt16 <<< p.symbolShift.toUInt16) ||| bits.toUInt16

def HuffmanProgram.unpack (p : HuffmanProgram) (entry : UInt16) : UInt8 × UInt8 :=
  ((entry >>> p.symbolShift.toUInt16).toUInt8, (entry &&& p.widthMask.toUInt16).toUInt8)

def readWeightsC :=
  let p := weightsProgram
  String.intercalate "\n" [
    s!"static bool read_weights(Input in, uint8_t weights[{p.capacity}], unsigned *count)",
    "{",
    s!"    Z16Entry table[{p.tableSize}];",
    "    unsigned log;",
    "    Bits b;",
    s!"    if (!read_fse(&in, table, &log, {p.maxLog}, {p.alphabet}) ||",
    s!"        !start_bits(&b, in) || b.left < {p.states} * log) return false;",
    "    uint64_t word = look(&b);",
    "    unsigned first = field(&word, log);",
    "    unsigned second = field(&word, log);",
    s!"    b.left -= {p.states} * log;",
    "",
    "    /* Unlike sequences, weights have no explicit count. Both final",
    "     * symbols are emitted when the next transition would run out. */",
    s!"    for (unsigned i = 0; i < {p.rounds}; ++i)" ++ " {",
    "        Z16Entry entry = table[first];",
    "        weights[i] = entry.symbol;",
    "        if (entry.bits > b.left) {",
    "            weights[i + 1] = table[second].symbol;",
    s!"            *count = i + {p.states};",
    "            return true;",
    "        }",
    "        first = second;",
    "        word = look(&b);",
    "        second = entry.base + field(&word, entry.bits);",
    "        b.left -= entry.bits;",
    "    }",
    "    return false;",
    "}"]

def readHuffmanC :=
  let p := huffmanProgram
  String.intercalate "\n" [
    "static bool read_huffman(Input *in, uint16_t *table, unsigned *log)",
    "{",
    "    const uint8_t *header = take(in, 1);",
    "    if (!header) return false;",
    "    unsigned count;",
    s!"    uint8_t weights[{weightsProgram.capacity}];",
    s!"    if (*header >= {p.directAt})" ++ " {",
    s!"        count = *header - {p.bias};",
    s!"        const uint8_t *p = take(in, (count + 1) / {p.perByte});",
    "        if (!p) return false;",
    "        for (unsigned i = 0; i < count; ++i)",
    s!"            weights[i] = i & 1 ? p[i / {p.perByte}] & {p.weightMask} : p[i / {p.perByte}] >> {p.weightBits};",
    "    } else {",
    "        Input encoded = {take(in, *header), *header};",
    "        if (!encoded.p || !read_weights(encoded, weights, &count)) return false;",
    "    }",
    "",
    "    /* The omitted last weight must complete a power of two. */",
    s!"    unsigned total = 0, ranks[{p.rankCount}] = " ++ "{0};",
    "    for (unsigned i = 0; i < count; ++i) {",
    "        unsigned w = weights[i];",
    s!"        if (w > {p.maxWeight}) return false;",
    "        if (w) total += 1u << (w - 1);",
    "        ++ranks[w];",
    "    }",
    s!"    if (!total || total >= {p.limit}) return false;",
    "    *log = floor_log2(total) + 1;",
    "    unsigned rest = (1u << *log) - total;",
    "    if (rest & (rest - 1)) return false;",
    "    unsigned last = floor_log2(rest) + 1;",
    "    weights[count++] = (uint8_t)last;",
    "    ++ranks[last];",
    s!"    if (ranks[1] < {p.minRank} || (ranks[1] & 1)) return false;",
    "",
    "    /* Sort by weight, then symbol. Each entry packs symbol and width. */",
    "    unsigned pos = 0;",
    "    for (unsigned w = 1; w <= *log; ++w) {",
    "        unsigned n = ranks[w] << (w - 1);",
    "        ranks[w] = pos;",
    "        pos += n;",
    "    }",
    "    for (unsigned i = 0; i < count; ++i) {",
    "        unsigned w = weights[i];",
    "        if (!w) continue;",
    s!"        uint16_t entry = (uint16_t)((i << {p.symbolShift}) | (*log + 1 - w));",
    "        for (unsigned n = 1u << (w - 1); n; --n) table[ranks[w]++] = entry;",
    "    }",
    "    return true;",
    "}"]

end RegScript.RestrictedC

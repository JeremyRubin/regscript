# Keeping Stwo arithmetic in 64-bit words

Keeping Stwo arithmetic in 64-bit words removed 41,700 executed body
instructions in the model. It saved only 98 compressed bytes and used
more space to store intermediate results. The comparison uses the
ScriptNum interpreter at `e93dc658`. The later fixed-word routine
program has its own C and Python replay.
[Pinned checkout](../README.md#historical-measurements) ·
[Fixed-word measurements](release.md)

The ScriptNum ISA computed wrapping 64-bit sums and differences and
both halves of a 64-bit multiplication. Its arithmetic read and wrote
minimal ScriptNums. On the pinned proof, the
native arithmetic handler decodes 228,466 operands across `ADD`,
`SUB`, `MUL`, `LT` and `NUMEQUAL`. An explicit word representation
could keep intermediates numeric until a byte consumer needs them.
[Arithmetic specification](../../../register-script.md#arithmetic-and-comparisons) ·
[Native arithmetic](../../../interpreter/policy.c) · [Opcode counts](opcodes.md)

## Witness and hash boundaries

The proof supplies 4,332 numerical hints as four little-endian bytes
each, 6,486 opaque 32-byte values and two eight-byte nonces. A
`LOAD U32LE` reads four bytes, advances the witness cursor once, and
zero-extends to a word. The verifier still checks `x < 2³¹ − 1`. A
generic `UNPACK ULE` can also convert a byte string already in a
register, such as part of a hash. `PACK` returns bytes to a register
for a hash or concatenation. The witness remains read-only.

```text
x = LOAD(U32LE)                     # consume four witness bytes
VERIFY(x < 0x7fffffff)
t = x * y                           # y is another checked M31 word
s = (t & 0x7fffffff) + (t >> 31)
if s >= 0x7fffffff: s -= 0x7fffffff
transcript_item = PACK(s, SCRIPTNUM)
```

The pseudo-instructions name the external encoding. A variable-length
input also needs framing and a canonical decoding rule. In the word
model, addition and subtraction wrap at 64 bits, `LT` is signed,
and multiplying two words produces high and low halves. Hashes,
signatures and other opaque values can span many words and continue
to use the byte-string operations.

For the numeric value 128 the input field is `80 00 00 00`. Minimal
positive ScriptNum is `80 00`, and minimal unsigned little-endian
is `80`. The frozen proof uses the ScriptNum packing path 2,784
times and the unsigned packing path 64 times. Hashing eight word
bytes would produce a different transcript. Elements has a related
precedent in its explicit ScriptNum, LE32 and LE64 conversions.
[Stwo conversion sites](../stwo.py) · [Elements opcode interop](https://bitcoincore.reviews/29221#existing-opcode-interop)

| Encoding of the numerical hints | Total proof and hint bytes | Change |
| --- | ---: | ---: |
| Fixed LE32, original witness | 224,896 | — |
| Unsigned LEB128 | 227,721 | +2,825 |
| Bitcoin CompactSize integers | 228,416 | +3,520 |
| CompactSize length followed by minimal ScriptNum | 228,460 | +3,564 |
| Fixed LE64 | 242,224 | +17,328 |
| Packed 31 bits, byte-aligned at the end of each numeric run | 224,377 | −519 |

These sizes come from reading the pinned `hint_layout` in witness
order. The opaque data contributes 207,568 bytes to every row. Of
4,332 field elements, 3,492 need five ULEB128 bytes. There are 311
consecutive runs of numeric reads. The 31-bit row rounds each run up
to a whole byte and assumes its length is known from the program.
[Frozen witness and read layout](../replay.py)

## Same proof, different arithmetic representation

The model keeps the call schedule and uses an eight-byte big-endian
view for word and Boolean results. This choice lets the existing
most-significant-bit-first `SLICE` extract a 31-bit field directly.
Fixed LE32 witness reads and the two transcript formats retain their
specified byte order. A compiler could instead choose word-level
logical extraction independently of its host's memory layout.

| Stwo compilation | Decoded program | 4h stream | Body instructions executed | Peak occupied result tape |
| --- | ---: | ---: | ---: | ---: |
| Current RegScript | 105,861 B | 11,732 B | 254,569 | 490,613 B |
| Words, separate byte read and unpack | 115,874 B | 11,636 B | 217,201 | 596,740 B |
| Words, fused field load | 115,872 B | 11,634 B | 212,869 | 596,740 B |

In this encoding numeric literals in call operands take eight bytes.
That makes the decoded program larger, but 4h compresses the padding.
The fused variant saves 98 compressed bytes, or 98 WU in the same
depth-zero P2MR fixture. Each of the 64,532 calls still executes.
The reference replay compares all 9,491 SHA-256 preimages in order.
The tape estimate retains the current four-byte end offsets and
excludes any additional type tags or host alignment. The full word
model has no native timing or calibrated work tariff.

## Native controls on the existing byte representation

The M31 reduction runs its high-half extraction 8,762 times. For a
product `t` of two canonical field elements, `t ≤ (P − 1)²` and
`(t & P) + (t >> 31)` is below `2P`. One conditional subtraction
therefore brings the sum into the field range.
One control uses a four-byte logical-shift instruction to replace
the five ordinary instructions that obtain the high half. A second
control combines a four-byte witness read with numerical conversion.
It preserves the explicit field range check. Each control makes a
single change from the same baseline and retains ScriptNum arithmetic.

| Raw program on Apple M4 | Body instructions | 4h stream | Native median ms, run 1 / run 2 |
| --- | ---: | ---: | ---: |
| Current | 254,569 | 11,732 B | 5.637 / 5.749 |
| Logical shift for the high half | 219,521 | 11,716 B | 5.075 / 5.255 |
| Fused LE32 witness load | 250,237 | 11,723 B | 5.545 / 5.650 |

These timings use the raw P2MR spends, one executable with Core's
ARM SHA backend and the same staged C evaluator. Each run rotates
nine batches of sixteen validations per variant. The timings cover
authentication and execution from a parsed transaction. The 4h
column measures the same programs separately with the published
decoder as an oracle. Each control accepted the original proof and
rejected the altered proof streams in the replay harness.

## Replay the fixed-word model and native controls

From the repository root, use the [pinned Stwo checkout](README.md#reproduce)
and the [published 4h decoder](../ladder/README.md#reproduce).

```sh
python3 -B studies/stark/routines/word_model.py "$STWO" --reference-decoder build/ladder/s4h_header.py
python3 -B studies/stark/routines/word_controls.py "$STWO" --out build/word-controls \
  --reference-decoder build/ladder/s4h_header.py
```

The second command writes the native library, three serialized spends
and replay counts. To repeat the paired timing, use the native harness
from the routine benchmark built with `RS_BENCH_GSR_P2MR`. Its first
and third arguments are the original and grammar-P2MR macro GSR spend
files from that benchmark.

```sh
"$BENCH" "$GSR_SPEND" build/word-controls/libregister.so "$GSR_P2MR_SPEND" \
  baseline build/word-controls/baseline.hex shift build/word-controls/shift.hex \
  load build/word-controls/load.hex
```

## Reproduce the witness sizes

Use the pinned `STWO` checkout from the routine replay. This counts
the proposed serializations of each field without changing the proof
used for the execution measurements.

```sh
PYTHONPATH=studies/stark python3 -B - "$STWO" <<'PY'
from itertools import groupby
from pathlib import Path
import sys
from routines.compiler import varuint
from replay import upstream_fixture
from script_vm import compact_size, encode_script_num

profile, chunks, _ = upstream_fixture(Path(sys.argv[1]))
reads = [(numeric, chunks[chunk][offset:offset + size])
         for chunk, offset, size, numeric in profile["hint_layout"]]
assert b"".join(data for _, data in reads) == b"".join(chunks)
assert all(len(data) == 4 for numeric, data in reads if numeric)
fields = [int.from_bytes(data, "little") for numeric, data in reads if numeric]
assert all(n < 2**31 - 1 for n in fields)
opaque = sum(len(data) for numeric, data in reads if not numeric)
for encode in (varuint, compact_size, encode_script_num):
    items = [encode(n) for n in fields]
    count = sum(map(len, items))
    if encode == encode_script_num:
        count += sum(len(compact_size(len(v))) for v in items)
    print(encode.__name__, opaque + count)
runs = [sum(1 for _ in run) for numeric, run in groupby(reads, key=lambda v: v[0]) if numeric]
print("packed31", opaque + sum((31 * n + 7) // 8 for n in runs))
PY
```

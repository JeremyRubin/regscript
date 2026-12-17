# 4HALF as a P2MR program encoding

We tried Julian Moik’s stage 4h codec with raw-first authentication.
The name 4HALF reads “For Hal Finney” or “four halves.” The encoder
prices literal bytes and matches, including references to the last
three distances. Its small decoder and explicit bit grammar made it a
useful baseline. We kept the [2 KiB page schedule](page-scheduling.md)
in the [compact Zstd draft](../../p2mr-program-compression.md).

## What changed the choice

Each pair below uses the same decoded program and proof. Sizes include
the selector and all framing. Times are median microseconds per decode
on an Apple M4, excluding hashing and execution.

| Recursive Stwo | 4HALF bytes | Compact Zstd bytes | 4HALF µs | Compact Zstd µs |
| --- | ---: | ---: | ---: | ---: |
| Batched calls | 5,871 | 5,786 | 50.0 | 20.0 |
| Plain calls | 18,970 | 17,648 | 152.0 | 90.1 |

For plain calls the 4HALF time uses contiguous output. Only the compact
decoder paid for slot checks in this timing. Its 16 KiB match limit
left three free slots at peak. The 4HALF parse left one. Across 54
paired playground spends with raw fallback, compact Zstd saved bytes
on 16 RegScript witnesses and tied on 38. On GSR it won 23, tied
14 and lost 17. [Measurements and reproduction](zstd16/README.md)

The 4HALF decoder was smaller and its verification went further. Lean
proves agreement between its native decoder model and a bit reader
on rejection and on every output byte. That theorem concerns the
inner stream. The [placement theorem](../../lean/RegScript/PageSchedule.lean)
is independent of codec choice.
[Wire proof](../../lean/RegScript/FourHWire.lean) ·
[Native correspondence](../../lean/RegScript/FourHNativeDecode.lean) ·
[Decoder](../../p2mr-program-compression/four_h.cpp) ·
[Tests](ladder/test_wire.py)

## Historical wire format

These assignments describe the experiment only. The original split
used `04` through 131,072 decoded bytes, including empty programs,
and `05` above that size. To reproduce these streams use the
[parser](ladder/parse.py) and [writer](ladder/wire.py) directly.
[Moik’s description][4h] · [Original decoder][decoder]

### 4HALF

A tagged 4HALF item is the byte `04` followed by one stream in Julian
Moik's stage 4H format. Bit positions start immediately after `04`.
The same definition applies inside 4HALF-P2.
[Worked example with bit offsets](#worked-4half-stream)

#### Bits and decoded size

Number the stream bytes from zero and the bits in each byte from zero
(least significant) through seven. Advance one bit cursor through the
whole stream. `read(n)` consumes the next `n` bits, taking the first
as the low bit of an unsigned integer. `read(0)` returns zero without
advancing. Reject any read that would pass the end. Huffman codewords
use the same cursor and byte order, but their **first bit is the most
significant bit of the codeword**.

Read `D = read(22)`, the exact number of bytes this stream produces.
Inside 4HALF-P2 this length must match the outer program length.
For stream bytes `b[0..2]`, this is
`b[0] + 256*b[1] + 65536*(b[2] & 63)`. At top level apply the
[resource limits](../../p2mr-program-compression.md#resource-limits) before allocating output. The next
field begins at stream bit 22 (bit 6 of byte 2). There is no alignment
between fields, tables, or commands.

#### Canonical Huffman tables

The stream defines three prefix codes. The maximum width `B` is 7 for
the meta table and 15 for each payload table. Width zero omits a
symbol. Given the widths indexed by numeric symbol, construct each
table as follows. Here `count[n]` is the number of symbols of width
`n`, for `1 ≤ n ≤ B`.

```text
first = 0
for n = 1 through B:
    next[n] = first
    end = first + count[n]
    reject if end > 2^n
    first = 2 * end
reject unless end == 2^B

for symbol in increasing numeric order:
    n = width[symbol]
    if n > 0:
        assign symbol the n-bit representation of next[n], including leading zeros
        next[n] += 1
```

These checks require an exactly filled code space for every table,
including an unused distance table. To decode a symbol, start with an
empty prefix and append successive stream bits until the prefix equals
an assigned codeword. For example, a three-bit codeword `110` consumes
the bits `1, 1, 0` in that order. Reject if no codeword matches.

1. Read `N = 4 + read(4)`. Read `N` three-bit widths starting at bit
   26, assigning each to the next symbol in this permutation of the
   19-symbol meta alphabet. Set the other widths to zero. Build the
   meta table by **numeric** symbol order.

   ```text
   16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15
   ```

2. Decode a single sequence of **437 widths** using the meta table.
   A symbol from 0 through 15 appends that width once. Symbol 16
   appends `3 + read(2)` copies of the previous width, which may be
   zero. Reject symbol 16 when the sequence is empty. Symbol 17
   appends `3 + read(3)` zeros and symbol 18 appends `11 + read(7)`
   zeros. Reject a run that would take the sequence past 437.
3. Split the finished sequence after its first 400 entries. Those
   entries are the widths of literal/match symbols 0 through 399. The
   remaining 37 are the widths of distance symbols 0 through 36. A run
   may cross this split, and symbol 16 at the first distance width can
   repeat the last literal/match width. Build both payload tables.

#### Literals, matches and termination

Start with empty output and three recent distances `[1, 2, 3]` in
most-recent-first order. While the output has fewer than `D` bytes,
decode one literal/match symbol `s`.

- For `0 ≤ s ≤ 255`, append the single byte `s` and retain the
  current recent list.
- For `256 ≤ s ≤ 399`, let `mode = (s − 256) div 36` and
  `slot = (s − 256) mod 36`, using integer quotient and remainder.
  Decode the match length using the length slot below. Read these
  extra bits before any distance symbol or distance extra bits.

Each slot represents its base plus `read(extra[slot])`. For lengths the
base of slot 0 is 3. For distances it is 1. In each alphabet,
`base[i+1] = base[i] + 2^extra[i]`. The full arrays of extra-bit
counts are given in increasing slot order.

```text
length extra[0..35] =
  0,0,0,0,0,0,0,0, 1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4, 5,5,5,5,
  8,9,10,11,12,13,14,15
distance extra[0..36] =
  0,0,0,0, 1,1, 2,2, 3,3, 4,4, 5,5, 6,6, 7,7, 8,8, 9,9,
  10,10, 11,11, 12,12, 13,13, 15,16,17,18,19,20,21
```

For a match, let `[a, b, c]` be the current recent list. Update it
once per match according to the mode. An explicitly coded distance
can duplicate an existing entry.

| Mode | Selected distance | New recent list |
| ---: | --- | --- |
| 0 | Decode one distance symbol `i`, then `d = base[i] + read(extra[i])` from the distance alphabet | `[d, a, b]` |
| 1 | `a` | `[a, b, c]` |
| 2 | `b` | `[b, a, c]` |
| 3 | `c` | `[c, a, b]` |

Require `1 ≤ distance ≤ len(output)` and
`length ≤ D − len(output)`. For each byte of the match, in order,
append `output[len(output) − distance]` using the output length
*at that iteration*. This permits a match to copy bytes produced
earlier in the same match.

Stop exactly at `D` output bytes. There is no end symbol. Consume zero
to seven bits to reach the next byte boundary, requiring every such bit
to be zero. Require the cursor to be at the end of the item. Any extra
byte, including `00`, fails. For `D = 0` read and validate all three
tables, then apply the padding and end checks immediately. Return the
complete output only if decoding succeeds.

#### A literal-only encoder

A simple 4HALF encoder can emit any program within the size limits
without matches. Give meta symbols 0, 1 and 8 widths 1, 2 and 2
respectively, with all other meta widths zero. Write `D`, set
`N = 18` by writing 14 in the four-bit field, and transmit the
18 meta widths in the permutation above. Using that table, emit width
8 exactly 256 times, width 0 exactly 144 times, width 1 twice, and
width 0 exactly 35 times. The literal code for byte `v` is then its
eight-bit binary representation. Write each such codeword most
significant bit first and finish with zero padding. For the single
program byte `41` this recipe produces the following 99-byte item.
Here `(xx × n)` means `n` consecutive copies of hex byte `xx`.

```text
04 0100800388 (00 × 4) 40 (ff × 64) (00 × 18) 05 (00 × 4) 41
```

Literal-only streams have no match dependencies. Large programs
still need a schedule that meets the leaf's execution rules.
The [relay encoder](ladder/parse.py) searches for shorter streams.

### 4HALF-P2

Partition the decoded program into consecutive 2,048-byte pages,
numbered from zero. The last page can be short. A page owns a whole
slot from its arrival until the next page assigned that slot.

```text
N       = ceil(D / 2048)
T       = ceil(6 * (N - 64) / 8)
item    = 05 || uint24le(D) || choices[T] || 04 || stream
page(x) = floor(x / 2048)
```

Read all 24 bits of the unsigned little-endian length. After exactly
`T` schedule bytes, require a complete tagged [4HALF](#4half) item.
Require its 22-bit decoded length to equal `D` before decoding. Apply
4HALF's ordinary history, distance, padding and exact end rules across
the whole program. There is no restart at a page boundary. The inner
`04` never invokes raw authentication or another wrapper.

#### Slot choices

Use 64 slots numbered 0 through 63. Page `i < 64` occupies slot `i`.
For each subsequent page in order, read one six-bit unsigned slot
number from `choices`, low bit first, with the same bit order as
4HALF. Any unused high bits of the last schedule byte must be zero.
Reject truncation. For example, choices 1, 2, 3, 4 pack as `81 30 10`.

Assign the slot **before** emitting the first byte of the new page.
This overwrites the previous occupant in full. The same slot may be
chosen again immediately. Pages at different offsets remain distinct
even if all their bytes agree. Define `end[p]` as the last page at
which page `p` is available, inclusive. The following pass computes it.

```text
for p in 0 .. N-1: end[p] = N-1
for s in 0 .. 63:  resident[s] = s
for i in 64 .. N-1:
    s = next_six_bits(choices)
    end[resident[s]] = i-1
    resident[s] = i
```

#### Match reads

For each 4HALF match at distance `d`, apply the following check to
**every** destination byte offset `x` in increasing order, including
bytes copied from earlier in the same match.

```text
require end[page(x-d)] >= page(x)
```

An unavailable source fails the input even if the implementation has
all decoded bytes. A decoder can check just the final destination for
each source page within the match because destination offsets only
increase. Check all matches, including those in unreachable code and
after a leaf's early-success marker. Authenticate the resulting `D`
bytes as one program. [Worked boundary example](#worked-4half-p2-item)

## Historical examples

### Worked 4HALF stream

The following 21-byte P2MR item contains Moik’s 20-byte worked example.
Offsets start at bit 0 of byte `29`, immediately after the selector.
Symbol numbers are decimal and program bytes are hexadecimal.

```text
04 290080630100000000618cc974e68f18d606630f
```

| Stream bits (inclusive) | Decoded value |
| --- | --- |
| 0–21 | `D = 41` |
| 22–25 | Field value 14, so 18 meta widths follow |
| 26–79 | Present meta symbols and codewords are 1 → `110`, 2 → `10`, 17 → `111`, 18 → `0` |
| 80–147 | The resulting literal/match codewords are 81 → `00`, 118 → `01`, 126 → `10`, 344 → `11`. The distance codewords are 0 → `0` and 1 → `1` |
| 148–151 | `01`, `10` emit literal bytes `76 7e` |
| 152–156 | `11` gives symbol 344, mode 2, length slot 16. The next three bits `1,1,0` give extra value 3. Copy 35 + 3 bytes from distance 2 |
| 157–158 | `00` emits literal byte `51` |
| 159 | One zero padding bit |

The output is `76 7e` repeated 20 times followed by `51`. Replacing
the final byte `0f` with `8f` sets the padding bit and must fail.
Appending a zero byte to the original item must also fail.

Two further tagged items exercise empty output and the recent-distance
update. Item `0400008003010000000020fcff7f1303` produces zero bytes.
Item `040a0080030100000000419aef2f32f0300583c101` produces the ASCII
string `XYYYYXYXYX`. After emitting `XY`, its first match explicitly
selects distance 1, giving recent list `[1, 1, 2]`. After two more
literals, its last match selects the third entry and copies from
distance 2.

### Worked 4HALF-P2 item

Let `P` be 131,074 copies of byte `41`. These two items decode to
the same program. They test transport and authentication independently
of execution. The minimum physical witness size is 8,193 bytes.

```text
05 020002 00 04 020082030100000000206dfec3ed1123ffffff1f
05 020002 01 04 020082630100000080416cf3979a5d7a997485ff8fff7fff7f
```

Both have 65 pages and one schedule byte. The first is the canonical
candidate without execution reads. The second emits a literal, two
65,535-byte matches at distance 1, and a three-byte match at distance
131,071. That last match copies offsets 0, 1 and 2 to offsets
131,071, 131,072 and 131,073. Slot 1 is overwritten just before the
second copied byte, leaving page 0 available. Choosing slot 2 instead
also works. Changing the second item's choice to `00` fails because
it evicts page 0 too early. Setting either high padding bit fails on
both items.

```text
SHA256(P)  = acc4b53205484487b34e04fbb2571f4b352daeb8000ae09ce52c3b3561727c47
TapLeaf da = 842c39449ba8c75cb68fc7460441aad50c3e49fbe9a0a100ed10a7f6d9490f0f
```

[4h]: https://gist.github.com/jmoik/cd5afdebf111c76b868802fc37c719f4/bd9c93784f80b702fe3e52e247cece12091fdfdd
[decoder]: https://gist.githubusercontent.com/jmoik/cd5afdebf111c76b868802fc37c719f4/raw/0cbbed589f6999746f178786e2201c61d8a69dca/s4h_header.py

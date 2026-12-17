# Compact Zstd for resident and scheduled programs

**When the whole program fits in memory, use it all as match history.**
The 107,297-byte batched Stwo program fits in the 128 KiB output pool.
Encoding it as one block saves 394 bytes over a 16 KiB window without
increasing decoder memory. Its compact item is 85 bytes smaller than
4HALF and took about half as long to decode in this trial.

This is a research implementation. The draft still specifies 4HALF
and 4HALF-P2. We budget one byte for a hypothetical selector without
assigning a value. The short name `z16` identifies the prototype.

## What goes on the wire

We used the ordinary level 20 Zstd encoder with a known input length
and no dictionary or checksum. The decoded length `D` determines both
the window and the block layout. Keep the encoded blocks, including
their entropy tables and bitstream end markers. Replace the frame
magic, descriptor, window and content size with one minimally
encoded Bitcoin CompactSize for `D`.

```text
item = selector || CompactSize(D) || choices || blocks
```

| Decoded bytes | Encoder windowLog | Match history | Slot choices | Blocks |
| --- | ---: | --- | --- | --- |
| 1 through 131,072 | 17 | Entire decoded prefix | None | Contents of one compressed block |
| 131,073 through 4,000,000 | 14 | Up to 16 KiB | P2 schedule | Ordinary Zstd blocks with their headers |

The resident format also drops the three-byte block header. The end of
the item tells us the block length, and the type and final flag are
fixed. If the encoder emits a raw block, an RLE block or more than
one block at these sizes, use the raw program. Empty programs stay
raw too. Larger programs keep the block headers so the decoder can
find boundaries and handle mixed block types.

The [P2 slot choices](../../../p2mr-program-compression.md#slot-choices)
take six bits per 2 KiB page after the first 64, rounded up to a whole
byte with zero high padding. The size determines the schedule length.
There is no inner selector, second length or restart at a page boundary.

The [adapter](compact.py) restores the original frame byte for byte
without recompression. For a resident payload of `n` bytes it puts back
the little-endian 24-bit block header `(n << 3) | 5`. The benchmark
compares the rebuilt frame with the encoder output and decodes it
with stock libzstd. The [C decoder](z16.c) reads the compact body
directly. Stock tools need the frame restored first.

## Why the batched verifier got smaller

The [batched program](../p2-codecs.md#batched-calls) has useful
repetitions far apart. For example, at offset 81,056 a single match
copies 1,132 bytes starting at offset 8,103. A 16 KiB window puts
that source out of reach. It also limits each block to 16 KiB,
so the encoder must split this program into at least seven blocks.

We changed one limit at a time, holding the program and compression
level fixed. The first three rows count a selector, a five-byte
CompactSize and all block records. Only the last row is the current
resident format.

| History limit | Block limit | Blocks | Item bytes | Saved in this step |
| --- | --- | ---: | ---: | ---: |
| 16 KiB | 16 KiB | 7 | 6,180 | — |
| 128 KiB | 16 KiB | 7 | 6,005 | 175 |
| 128 KiB | 128 KiB | 1 | 5,789 | 216 |
| 128 KiB | One implicit block | 1 | 5,786 | 3 |

Most of the gain from one block comes from sharing entropy tables.
At the wider window the seven blocks spend 398 bytes describing
Huffman and FSE tables, compared with 135 bytes for one block.
To isolate the effect of history in the second row, use libzstd
1.5.7 with `ZSTD_c_windowLog=17` and its experimental
`ZSTD_c_maxBlockSize=16384` before `ZSTD_compress2`.

| Stwo spend | 4HALF item | Framed Zstd item | Compact item | Compact witness | Witness change vs 4HALF |
| --- | ---: | ---: | ---: | ---: | ---: |
| Batched calls | 5,871 | 5,793 | 5,786 | 230,693 | −85 B |
| Plain calls | 18,970 | 17,657 | 17,648 | 242,555 | −1,322 B |

Each framed comparison uses the same blocks as its compact counterpart.
Level 18 also produced a 5,786-byte batched item. We kept level 20
to check the exact frame hashes from the earlier study.

Batched calls replace nine frame bytes and three block header bytes
with a five-byte CompactSize. [Plain calls](../p2-codecs.md#plain-calls)
use the 16 KiB window and the same 35-byte schedule as before. They
replace ten frame bytes, the three-byte outer length and the inner
selector with one five-byte CompactSize. Replaying both spends at
the new witness sizes reproduced the original execution results.

## Where the bytes matter in the playground

The [per-input measurements](sizes.csv) give candidate item sizes
including selectors and full witness sizes after raw fallback.
A blank compact item means the encoder produced no candidate.
Each catalog input keeps raw on a tie, on exceeding the 16× expansion
bound or when a checked execution budget would fail. GSR sizes are
projections without an execution or funding check.

| Catalog | Inputs | Use framed Zstd | Use compact Zstd | Newly compressed |
| --- | ---: | ---: | ---: | ---: |
| RegScript | 76 | 13 | 17 | 4 |
| GSR | 75 | 41 | 43 | 2 |

For the 85-byte RegScript program `signature-site-restore`, the framed
item takes 86 bytes. Dropping eight redundant bytes gives a 78-byte
item and shrinks the witness from 250 to 243 bytes. The other new wins
are `shrincs-stateful` (2 bytes), `introspection-matt-counter`
(2 bytes) and `introspection-caboose-counter` (3 bytes). The two GSR
delegation inputs save one byte each.

On the [same 54 paired spends](../playground-codecs.md#same-54-spends-in-regscript-and-gsr),
compare each compact witness directly with its 4HALF counterpart.
Both choices can fall back to raw.

| Language | Compact smaller | Same size | 4HALF smaller | Median gain when compact wins |
| --- | ---: | ---: | ---: | ---: |
| RegScript | 16 | 38 | 0 | 10 B |
| GSR | 23 | 14 | 17 | 13 B |

The language comparison stays the same in all 54 pairs. RegScript
has the smaller witness in 39, GSR in 15.

Widening the resident window leaves every catalog witness size
unchanged. Only the four wide-curve GSR examples exceed 16 KiB.
Their smaller candidates still exceed the 16× expansion bound, so
they stay raw.

## Measured decode times

| Decoder | Batched calls, µs | Plain calls, µs |
| --- | ---: | ---: |
| Upstream educational C decoder | 69.4 | 289.5 |
| 4HALF | 49.3 | 150.5 |
| Compact C decoder | 24.6 | 132.8 |
| libzstd, fresh context | 15.4 | 72.4 |
| libzstd, reused static context | 15.3 | 72.1 |

Only the compact decoder on plain calls pays for schedule reads,
eviction checks and copies between scattered slots. Its 224,222
output bytes pass through 64 slots of 2 KiB each. The 107,297-byte
batched program fits in memory without a schedule. The other rows
use contiguous output. A direct comparison of two scheduled
implementations still needs a native 4HALF-P2 decoder.

The catalog timing comparison counts a distinct program once if both
compact Zstd and 4HALF save witness bytes in the same example. Each
ratio uses that program's own median times, so the largest programs
carry the same weight as the smallest. A ratio below one favors the
compact decoder.

| Language | Distinct programs | Compact candidates | Both save bytes | Median z16 / 4HALF | Median z16 / static libzstd |
| --- | ---: | ---: | ---: | ---: | ---: |
| RegScript | 71 | 17 | 11 | 0.49 | 1.55 |
| GSR | 54 | 40 | 37 | 0.46 | 1.28 |

## Where the memory went

The [C implementation](z16.c) adapts the
[Zstandard 1.5.7 educational decoder](https://github.com/facebook/zstd/blob/v1.5.7/doc/educational_decoder/zstd_decompress.c)
under its [BSD license](LICENSE). It keeps the compressed input available
and reads one or four Huffman streams as literals are needed. It executes
each sequence immediately. A match reads directly from earlier output,
including the prefix just written when a copy overlaps.

* The [caller workspace](z16.h) holds 2,048 two-byte Huffman entries
  and 1,280 four-byte sequence entries, **9,216 bytes** in this build.
  There is no heap allocation or separate literal, sequence or history
  buffer. The stock static one-shot context took 95,984 bytes here.
* Resident decoding uses the `D` output bytes as history. P2 uses a
  128 KiB output pool instead. A 64-entry owner array lives on
  the stack. The decoder replaces the destination slot before checking
  the first source on each page. It splits copies at both source and
  destination boundaries. A missing source rejects the item.
* Apple Clang's `-fstack-usage` reports up to 1,600 bytes summed along
  the deepest decoder call path in this build, excluding library calls
  and the optional visitor. The contiguous 4HALF decoder uses 6,608
  bytes of stack here. Compiler stack sizes are platform specific.
* Excluding blank lines and comments, the implementation has 593 lines
  of C and 26 header lines, including P2. The existing contiguous
  [4HALF decoder](../../../p2mr-program-compression/four_h.cpp) has
  234 lines of C++ and 16 header lines.
* The larger source still compiles to a small object. macOS `size`
  reported 7,860 bytes of `__TEXT` for the restricted decoder, 7,844
  for 4HALF and 20,139 for the educational decoder. These figures
  include read-only constants and exclude the benchmark harness.

## Boundaries of the experiment

The item and decoded program are each limited to 4,000,000 bytes.
`z16_size` checks the length and schedule prefix before the caller
provides storage. Both decode entry points repeat that check. The
last block must end at the end of the item and total output must be
exactly `D` bytes.

A match distance must be positive and at most the output so far.
In a full resident block, the last three bytes can copy the first
three at distance 131,069. The [boundary tests](test.c) exercise
this match and a block with 32,768 sequences, which needs Zstd's
three-byte sequence count. The decoder bounds the count by the
remaining output after literals divided by three.

P2 also limits the distance to 16,384 bytes and requires each source
page to be present. **Equality with the window is intentional.**
[RFC 8878 §3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.4)
uses a strict comparison. We observed libzstd 1.5.7 emit exact-window
matches. The scheduled test accepts distance 16,384 and
rejects 16,385 even when the bytes are physically present.

Above 128 KiB, the prototype allows at most `1 + floor(D / 1024)`
blocks. This experimental cap limits how often a stream can rebuild
tables. It can exclude otherwise valid Zstd streams. Each P2 block
must produce between 1 and 16,384 bytes of output. In both formats
each block can build at most one Huffman table, one 64-entry weight
table and three sequence tables.

An FSE distribution needs at least two nonzero symbols. Weight decoding
stops after at most 255 explicit weights. Every Huffman stream must
produce its assigned literal count and consume its bits exactly.

For consensus we would still need an independently reviewed acceptance
specification and negative test vectors, worst-case cost measurements,
and integration with authentication and VM reads. The caller must check
the physical witness expansion bound before supplying output storage.
The callback can observe tentative pages before a later error, so its
output must be discarded on failure. This study checks match reads
during decoding and [VM reads separately](../check_codec_pages.py).

## Reproduce

The [native harness](bench.cpp) runs 32 warmups, then 27 batches of
96 calls per decoder, rotating their order. The [measurements](timings.csv)
give the 10th percentile, median and 90th percentile batch times per call
from the second of two runs. Both runs produced identical size rows.
Rows cover the two Stwo programs and each distinct catalog program
with a compact candidate. The harness checks each decoder's output
byte for byte before timing. P2 uses a visitor for this check only.
Timings exclude encoding, schedule generation, authentication and
VM execution. The machine was an Apple M4 running macOS 15.7.3 with
Apple Clang 16 at `-O2`.

From the repository root, the C tests need a C11 compiler and libzstd.
The [benchmark driver](bench.py) also needs Python 3.14 with Zstd support,
a C++17 compiler, pkg-config, the static libzstd archive and the
[pinned GSR checkout](../README.md#reproduce) at `$STWO`. Use libzstd
1.5.7 to reproduce the pinned stream hashes.

```sh
mkdir -p build
cc -std=c11 -O2 -Wall -Wextra -Werror studies/stark/zstd16/z16.c \
  studies/stark/zstd16/test.c $(pkg-config --cflags --libs libzstd) \
  -o build/test-z16
build/test-z16
PYTHONPATH=demo python3 -B -m unittest studies.stark.zstd16.test_compact
python3 -B studies/stark/zstd16/bench.py "$STWO" > build/stwo-z16.csv
```

For all rows, build the [site fixtures](../playground-codecs.md#reproduce)
and set `$ZSTD` to a Zstandard 1.5.7 source checkout. The upstream
educational decoder can exit on error, so the harness runs it only on
the two pinned Stwo frames with dictionary parsing disabled.

```sh
python3 -B studies/stark/zstd16/bench.py "$STWO" \
  --educational "$ZSTD/doc/educational_decoder" --wasm build/pages/wasm \
  --sizes build/sizes.csv > build/all-z16.csv
```

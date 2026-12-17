# Compact Zstd for scheduled programs

**Removing the Zstd frame helps most when a small program is just
short of breaking even.** The 85-byte RegScript program
`signature-site-restore` takes 86 bytes with an ordinary Zstd frame
and selector. Dropping eight redundant bytes gives a 78-byte item.
The witness shrinks from 250 to 243 bytes. The same change saves
only 5 and 9 bytes on the two large Stwo spends.

This is a research implementation. The draft still specifies 4HALF
and 4HALF-P2. We budget one byte for a hypothetical selector without
assigning a value. The short name `z16` identifies the prototype.

## What goes on the wire

Start with the ordinary level 20 Zstd encoder, a 16 KiB window, a
known input length and no dictionary or checksum. Keep the encoded
blocks, including their entropy tables and bitstream end markers.
Replace the frame magic, descriptor, window and content size with
a single minimally encoded Bitcoin CompactSize for the decoded
program length `D`.

```text
item = selector || CompactSize(D) || choices || blocks
```

| Decoded program length | Slot choices | Blocks |
| --- | --- | --- |
| 1 through 16,384 | None | Contents of one compressed block |
| 16,385 through 131,072 | None | Ordinary Zstd blocks with their headers |
| 131,073 through 4,000,000 | P2 schedule | Ordinary Zstd blocks with their headers |

The first row also drops the three-byte block header. The end of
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
without recompression. For a small payload of `n` bytes it puts back
the little-endian 24-bit block header `(n << 3) | 5`. The benchmark
compares the rebuilt frame with the encoder output and decodes it
with stock libzstd. The [C decoder](z16.c) reads the compact body
directly. Stock tools need the frame restored first.

## Where the bytes matter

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

Through 16 KiB, trimming saves **6–8 bytes** per eligible item before
fallback. Besides `signature-site-restore`, the new RegScript wins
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

| Stwo spend | 4HALF item | Framed Zstd item | Compact item | Compact witness | Witness change vs 4HALF |
| --- | ---: | ---: | ---: | ---: | ---: |
| Batched calls | 5,871 | 6,185 | 6,180 | 231,087 | +309 B |
| Plain calls | 18,970 | 17,657 | 17,648 | 242,555 | −1,322 B |

Both [16 KiB window frames](../p2-codecs.md#plain-calls) lose a
ten-byte frame header and gain a five-byte CompactSize. Plain calls
also drop the old projection's three-byte outer length and inner
selector. The 35-byte schedule is unchanged. Replaying both spends
at the new witness sizes reproduced the original execution results.

## Measured decode times

| Decoder | Batched calls, µs | Plain calls, µs |
| --- | ---: | ---: |
| Upstream educational C decoder | 92.7 | 286.6 |
| 4HALF | 48.2 | 148.5 |
| Compact C decoder | 31.1 | 132.4 |
| libzstd, fresh context | 24.2 | 72.5 |
| libzstd, reused static context | 24.2 | 72.3 |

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
| RegScript | 71 | 17 | 11 | 0.49 | 1.58 |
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
* P2 adds the 128 KiB output pool. A 64-entry owner array lives on
  the stack. The decoder replaces the destination slot before checking
  the first source on each page. It splits copies at both source and
  destination boundaries. A missing source rejects the item.
* Apple Clang's `-fstack-usage` reports up to 1,600 bytes summed along
  the deepest decoder call path in this build, excluding library calls
  and the optional visitor. The contiguous 4HALF decoder uses 6,608
  bytes of stack here. Compiler stack sizes are platform specific.
* Excluding blank lines and comments, the implementation has 592 lines
  of C and 26 header lines, including P2. The existing contiguous
  [4HALF decoder](../../../p2mr-program-compression/four_h.cpp) has
  234 lines of C++ and 16 header lines.
* The larger source still compiles to a small object. macOS `size`
  reported 7,812 bytes of `__TEXT` for the restricted decoder, 7,844
  for 4HALF and 20,139 for the educational decoder. These figures
  include read-only constants and exclude the benchmark harness.

## Boundaries of the experiment

The item and decoded program are each limited to 4,000,000 bytes.
`z16_size` checks the length and schedule prefix before the caller
provides storage. Both decode entry points repeat that check. The
last block must end at the end of the item and total output must be
exactly `D` bytes.

A match distance must be positive and at most both 16,384 bytes and
the output so far. **Equality with the window is intentional.**
[RFC 8878 §3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.4)
uses a strict comparison. We observed libzstd 1.5.7 emit exact-window
matches. The [boundary test](test.c) accepts distance 16,384 and
rejects 16,385 even when the bytes are physically present.

Above 16 KiB, the prototype allows at most `1 + floor(D / 1024)`
blocks. This experimental cap limits how often a stream can rebuild
tables. It can exclude otherwise valid Zstd streams. Each block
must produce between 1 and 16,384 bytes of output. Each sequence
consumes at least three bytes of the block's output budget. Each
block can build at most one Huffman table, one 64-entry weight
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
give the 10th percentile, median and 90th percentile batch times per call.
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

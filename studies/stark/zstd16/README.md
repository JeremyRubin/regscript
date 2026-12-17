# A fixed-memory Zstd decoder for P2

**The restricted decoder took 21% less time than 4HALF on plain calls
and 33% less on batched calls** with contiguous output. Reading and
writing scheduled pages added 17 µs on plain calls. The compressed bytes
are the same as in the [16 KiB window study](../p2-codecs.md#plain-calls).
That saves 1,313 witness bytes on plain calls and costs 314 bytes on
batched calls relative to 4HALF.

This is a research implementation. The draft still specifies 4HALF and
4HALF-P2. The short name `z16` below identifies this implementation only.

## Measured decode times

| Decoder | Batched calls, µs | Plain calls, µs |
| --- | ---: | ---: |
| Upstream educational C decoder | 90.9 | 281.7 |
| 4HALF | 47.2 | 146.6 |
| Restricted C decoder | 31.5 | 115.3 |
| Restricted C decoder using P2 slots | — | 132.2 |
| libzstd, fresh context | 23.9 | 72.2 |
| libzstd, reused static context | 23.9 | 72.0 |

Only the P2 row includes schedule reads, eviction checks and copies
between scattered slots. Its 224,222 output bytes pass through 64 slots
of 2 KiB each using a 35-byte schedule. The 107,297-byte batched program
fits in memory without a schedule. A direct comparison of two scheduled
implementations still needs a native 4HALF-P2 decoder.

We also checked 76 RegScript inputs and 75 GSR inputs from the
[playground study](../playground-codecs.md). The table below counts each
distinct program once and includes it if both compressed forms would
save witness bytes in the same example. Each ratio uses that program's
own median times, so the largest programs carry the same weight as the
smallest. A ratio below one favors the restricted decoder.

| Language | Distinct programs checked | Both forms save bytes | Median z16 / 4HALF | Median z16 / static libzstd |
| --- | ---: | ---: | ---: | ---: |
| RegScript | 71 | 11 | 0.49 | 1.55 |
| GSR | 54 | 37 | 0.47 | 1.30 |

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
  destination boundaries. A missing source rejects the frame.
* Apple Clang's `-fstack-usage` reports up to 1,568 bytes summed along
  the deepest decoder call path in this build, excluding library calls
  and the optional visitor. Compiler stack sizes are platform specific.
* Excluding blank lines and comments, the implementation has 586 lines
  of C and 26 header lines, including P2. The existing contiguous
  [4HALF decoder](../../../p2mr-program-compression/four_h.cpp) has
  234 lines of C++ and 16 header lines.
* The larger source still compiles to a small object. macOS `size`
  reported 7,388 bytes of `__TEXT` for the restricted decoder, 7,844
  for 4HALF and 20,139 for the educational decoder. These figures
  include read-only constants and exclude the benchmark harness.

## Boundaries of the experiment

The decoder accepts one ordinary frame. The frame and output are each
limited to 4,000,000 bytes. The content size must be present in one,
two or four bytes and match the caller's expected size. The dictionary
ID, checksum, unused and reserved flags must all be clear. The window
is at most 16 KiB. The last block must end at the end of the input.

A match distance must be positive and at most both the declared window
and the output so far. **Equality with the window is intentional.**
[RFC 8878 §3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.4)
uses a strict comparison. We observed libzstd 1.5.7 emit exact-window
matches. The [boundary test](test.c) accepts distance 1,024 in a 1 KiB
window and rejects 1,025 even when the bytes are physically present.

For decoded size `D`, the prototype allows at most
`1 + floor(D / 1024)` blocks. This experimental cap limits how often
a frame can rebuild tables while permitting blocks as small as the
minimum explicit window. It can exclude otherwise valid Zstd streams.
Each block must produce output except for a single final raw block
encoding the empty program. Each sequence consumes at least three
bytes of the block's output budget. Each block can build at most one
Huffman table, one 64-entry weight table and three sequence tables.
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
Each decoder's output is compared byte for byte before timing. P2 uses a
visitor for this check only. Timings exclude encoding, schedule generation,
authentication and VM execution. The machine was an Apple M4 running
macOS 15.7.3 with Apple Clang 16 at `-O2`.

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
python3 -B studies/stark/zstd16/bench.py "$STWO" > build/stwo-z16.csv
```

For all rows, build the [site fixtures](../playground-codecs.md#reproduce)
and set `$ZSTD` to a Zstandard 1.5.7 source checkout. The upstream
educational decoder can exit on error, so the harness runs it only on
the two pinned Stwo frames with dictionary parsing disabled.

```sh
python3 -B studies/stark/zstd16/bench.py "$STWO" \
  --educational "$ZSTD/doc/educational_decoder" --wasm build/pages/wasm \
  > build/all-z16.csv
```

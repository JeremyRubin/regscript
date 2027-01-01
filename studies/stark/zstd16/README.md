# Compact Zstd for resident and scheduled programs

## Packed Stwo replay

The two verifiers check the same 224,896 proof bytes. The packed batched
program fits in the 128 KiB resident buffer. The plain program needs
23 bytes of page choices, included in the compact item.

| Layout | Raw B | 4HALF item B | Framed Zstd item B | Compact item B | Compact witness B | Median decode µs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Batched | 106,075 | 5,912 | 5,851 | 5,844 | 230,751 | 49.4 |
| Plain | 190,626 | 19,058 | 17,733 | 17,724 | 242,631 | 210.1 |

Compared with the earlier encoding studied below, the batched program
shrank by 1,222 raw bytes and grew by 58 compact bytes. The plain program
shrank by 33,596 raw bytes and grew by 76 compact bytes. Both packed programs
use the same level 20 encoder and libzstd 1.5.7. The C decoder timings
exclude VM execution. These are the second run's medians. Under heavy
concurrent load the first run measured 77.9 and 1,209.7 µs respectively,
so use the timing columns for comparisons within a run.

[Sizes](packed-sizes.csv) · [Timings](packed-timings.csv) ·
[Frame hashes and page lifetimes](../packed-codecs.csv)

The resident Zstd row retains all 52 pages through the end of the block.
The scheduled row uses the last match reads from `z16_plan`. Combining
those reads with the execution trace requires at most 52 live slots.
The 4HALF rows use match reads from the reference decoder.

## Earlier encoding study

The remaining sections describe the earlier program and site fixtures.
The current benchmark uses the packed programs above.

**When the whole program fits in memory, use it all as match history.**
The 107,297-byte batched Stwo program fits in the 128 KiB output pool.
Encoding it as one block saves 394 bytes over a 16 KiB window without
increasing decoder memory. Its compact item is 85 bytes smaller than
4HALF and took about 40% as long to decode in this trial.

The [P2MR draft](../../../p2mr-program-compression.md) uses selector
`04` for both layouts. The short name `z16` identifies the reference
decoder. [4HALF research note](../4half.md)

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

The [adapter](../../../demo/compact_zstd.py) restores the original frame byte for byte
without recompression. For a resident payload of `n` bytes it puts back
the little-endian 24-bit block header `(n << 3) | 5`. The benchmark
compares the rebuilt frame with the encoder output and decodes it
with stock libzstd. The [C decoder](../../../p2mr-program-compression/z16.c) reads the compact body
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

### Encoding without libzstd

The [standalone encoder](../../../demo/basic_zstd.py) emits the same
format with greedy matches, raw or run-length literals and predefined
sequence tables. It needs only Python and the repository modules.
Both versions of each Stwo program decode to identical bytes in the
C and Lean decoders.

| Stwo program | Decoded bytes | Standalone item | Level 20 item |
| --- | ---: | ---: | ---: |
| Batched calls | 107,297 | 9,335 | 5,786 |
| Plain calls | 224,222 | 60,556 | 17,648 |

For plain calls, the standalone encoder starts a new block on each
2 KiB page. Every compression read stays on the current page, so an
execution-only placement suffices. Level 20 can match across pages
and use custom entropy tables. The standalone version is useful for
constructing valid witnesses. We keep level 20 for relay selection.
[Example and caller checks](../../../demo/README.md#standalone-compact-zstd-encoder)

### Other programs

The [site comparison](../../../web/size-comparison.html) also projects
the pinned GSR verifier with its original 56 proof items and a depth-zero
control block. Its 139,129-byte program takes 15,271 bytes including
three schedule bytes. The complete witness would occupy 240,341 bytes.
The benchmark verifies compression and match lifetimes for this row.
It has no GSR execution trace, so execution reads and funding remain
unchecked.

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
| Upstream educational C decoder | 69.5 | 294.4 |
| 4HALF | 50.0 | 152.0 |
| Compact C decoder | 20.0 | 90.1 |
| libzstd, fresh context | 15.5 | 72.8 |
| libzstd, reused static context | 15.4 | 72.9 |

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
| RegScript | 71 | 17 | 11 | 0.49 | 1.56 |
| GSR | 54 | 40 | 37 | 0.43 | 1.20 |

### What made decoding faster

We also timed three versions of the C decoder side by side on
identical inputs. Each row gives the median of [three runs](copy-timings.csv), rotating
the versions over 27 rounds per run. Each round measured 288 batched
or 96 plain decodes per version. The wire bytes and workspace stayed
the same.

| Decoder change | Batched calls, µs | Plain calls, µs |
| --- | ---: | ---: |
| Original compact decoder | 24.79 | 134.13 |
| Fixed-width copies for short matches | 22.52 | 118.28 |
| Also inline hot operations and handle local sequences together | 20.00 | 91.84 |

For example, copy a 23-byte match from a disjoint source by moving
bytes 0–15 and 7–22. Both writes put the same values in bytes 7–15.
This covers the exact destination without reading or writing beyond
either range. Apple Clang emitted 128-bit loads and stores for these
constant-width `memcpy` calls. The C code also works on machines
without those instructions. When a match reads bytes it produces,
the decoder seeds one period and doubles the initialized prefix.

For scheduled output, the decoder can handle a sequence of literals
and a match together when all the bytes read and written are inside
the current page. At offset zero it must first install the page in
its assigned slot. A match reaching into a previous page still needs
the slot owner check. This explains why the second change helps the
scheduled program more.

## Where the memory went

The [C implementation](../../../p2mr-program-compression/z16.c) adapts the
[Zstandard 1.5.7 educational decoder](https://github.com/facebook/zstd/blob/v1.5.7/doc/educational_decoder/zstd_decompress.c)
under its [BSD license](../../../p2mr-program-compression/LICENSE). It keeps the compressed input available
and reads one or four Huffman streams as literals are needed. It executes
each sequence immediately. A match reads directly from earlier output,
including the prefix just written when a copy overlaps.

* The [caller workspace](../../../p2mr-program-compression/z16.h) holds 2,048 two-byte Huffman entries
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
* Excluding blank lines and comments, the implementation has 624 lines
  of C and 28 header lines, including P2. The existing contiguous
  [4HALF decoder](../ladder/four_h.cpp) has
  234 lines of C++ and 16 header lines.
* The larger source still compiles to a small object. macOS `size`
  reported 9,400 bytes of `__TEXT` for the restricted decoder, 7,844
  for 4HALF and 20,139 for the educational decoder. These figures
  include read-only constants and exclude the benchmark harness.

## What Lean proves

For any tagged item and physical witness size, the [main theorem](../../../lean/RegScript/ZstdNativeDecode.lean)
states

```lean
theorem decode_eq (item : ByteArray) (physical : Nat) :
    decode item physical = decodeWith wire item physical
```

Here `decode` is the Lean model of the C decoder in `RegScript.Zstd.Native`.
Both sides either reject or return identical output bytes and an identical
trace of blocks, literal counts, match lengths and resolved distances.
The trace is a proof device. The C decoder can emit bytes as it goes.
The [executable decoder](../../../lean/RegScript/ZstdDecode.lean) agrees
with the same wire rules. Its `decode_bounds` theorem applies the work
limits to the trace of every accepted item.

### Proof sketch

1. [Read the prefix](../../../lean/RegScript/ZstdPrefix.lean). The
   little-endian length checks give the same result as canonical
   CompactSize parsing. The two sides agree on the physical size,
   16× expansion limit, schedule extent and padding. Every packed slot
   lookup fits inside that schedule, even across byte boundaries.
2. [Decode one block](../../../lean/RegScript/ZstdNativeBlock.lean).
   The native model uses buffered bit reads and lookup tables. The wire
   model reads individual bits. A separate [literal proof](../../../lean/RegScript/ZstdLiterals.lean)
   allows arbitrary request lengths followed by the remaining literals.
   A request past the end fails. Otherwise all splits give the same
   bytes and stream-end checks, so the block proof uses one request.
3. [Execute sequences](../../../lean/RegScript/ZstdNativeSequences.lean).
   The native loop copies each match immediately. The wire path saves
   the sequence and reconstructs the output later. After each sequence,
   the emitted prefix is exactly what replaying that much of the trace
   would produce. If installing a destination page evicts a match
   source, both paths reject.
4. [Iterate](../../../lean/RegScript/ZstdNativeDecode.lean). A successful
   block advances the output by precisely the count derived from its
   trace. Subtracting that count from the remaining space preserves the
   same bound for the next block. At the final block both sides require
   exact exhaustion of the input and exact fill of the output.

The [four entry point proofs](../../../lean/RegScript/ZstdABI.lean)
also check the API guards, including absent buffers and caller-supplied
sizes. `z16_size` checks only the prefix. `z16_decode` checks it again
before writing a resident program. `Native.resident_eq` includes the
host's size query and expansion check. [`BaseMode.verifyZstd_eq`](../../../lean/RegScript/BaseModeProof.lean)
then carries agreement through raw-first authentication, execution
and the returned work counters.

For `z16_decode_p2`, the [slot proof](../../../lean/RegScript/ZstdPhysical.lean)
replays logical writes over arbitrary initial slot contents. Ownership
ensures a match reads the right bytes. Observing each completed page
before reuse yields the full output in order, including a short final
page. For `z16_plan`, [`lastUse_le_iff`](../../../lean/RegScript/ZstdPlan.lean)
explains why simple overwrites work. Destination pages never decrease,
so the final entry for a source is the maximum of its own page number
and all destination pages that read it. Every such value fits in
`uint16_t`. Execution reads can extend these lifetimes.

### Supporting invariants

* **Work on acceptance and rejection.** In the
  [block and sequence model](../../../lean/RegScript/ZstdBounds.lean),
  charged literals plus three times the number of attempted sequences
  cannot exceed the declared output length. Successful traces fill
  that length exactly. Even a sequence that consumes zero input bits
  costs one attempt. A resident block permits at most 43,690 attempts.
  At 4,000,000 bytes the bounds are 1,333,333 attempts and 3,907 blocks.
* **Bit reads.** The [word proof](../../../lean/RegScript/ZstdWord.lean)
  relates little-endian loads to individual bits. Aligning a backward
  stream to a 64-bit word can lose up to seven bits. This leaves
  57 usable bits. The [sequence proof](../../../lean/RegScript/ZstdSequences.lean)
  covers reuse or refill at that boundary and repeat-offset updates.
  The [forward reader proof](../../../lean/RegScript/ZstdHeader.lean)
  shows that refilling the FSE count buffer preserves its unread bits
  and consumes exactly the bytes needed for each field.
* **Finite State Entropy (FSE).** The [native table builder](../../../lean/RegScript/ZstdNativeFse.lean)
  agrees with the reference count reader and placement rule. The
  [count and placement proofs](../../../lean/RegScript/ZstdFse.lean)
  bound the frequency arithmetic and show that one table traversal
  fills every non-reserved state exactly once. This takes at most 512
  advances, including skipped states. [State validity](../../../lean/RegScript/ZstdFseState.lean)
  covers every generated entry and each successor reached with a
  bit suffix of the specified width.
* **Entropy decoding.** The [entropy proof](../../../lean/RegScript/ZstdEntropy.lean)
  relates masked FSE placement to modular stepping. It compares packed
  Huffman lookup with searching canonical code intervals, then proves
  equivalence of five-code batches and scalar reads, including short
  tails and the deferred check for consuming too many bits. The
  [weight and rank proofs](../../../lean/RegScript/ZstdNativeEntropy.lean)
  show that a successful build fills the entire lookup table.
* **Copying.** The [short-copy proof](../../../lean/RegScript/ZstdCopy.lean)
  checks the two helper declarations printed by Clang and shares the
  width thresholds with the model. It proves that copying both ends
  gives the same bytes as a single exact copy. The [page proof](../../../lean/RegScript/ZstdMatch.lean)
  shows that splitting a match preserves byte-at-a-time semantics
  and takes at most 17 pieces for a 16 KiB match. This assumes a
  valid distance and the checked owners for the source and destination.
  The local sequence proof shows why that path stays on one page.

  The [output proof](../../../lean/RegScript/ZstdOutput.lean) shows
  why one ownership check per piece suffices, including when installing
  a new destination page evicts a source on its first byte.
  The [schedule proof](../../../lean/RegScript/ZstdPages.lean) connects
  the six-bit choices to the last page installed in each slot. A valid
  schedule whose last uses cover the match reads passes every such check.

### Where the proof stops

Lean [generates the decoder](../../../lean/README.md#generating-the-verifier-and-compact-decoder)
including the seven constant arrays. The [tree importer](../../../lean/RegScript/CSourceTree.lean)
uses Clang in C11 mode with libc fortification disabled. The kernel
checks all 31 functions in [`z16.c`](../../../p2mr-program-compression/z16.c)
against the typed syntax predicted by the programs. Separate checks
cover eight record declarations and the contents of the seven arrays.

The [slot reader](../../../lean/RegScript/ZstdNativeOutput.lean) proves
both the slot value and the bounds of the selected load.
[`floor_log2`](../../../lean/RegScript/HighBit.lean) has two checked
builds. The builtin and the portable shift loop give the same answer
on positive 32-bit inputs. Define `Z16_FORCE_PORTABLE` to test the loop.

The [review guide](../../../lean/PROOF_TRUST.md#compact-zstd) identifies
the remaining handwritten operations and the assumptions about C.
The proof assumes separate, backed spans and a read-only page visitor
that copies bytes before reuse. A caller discards partial output and
provisional visits on failure.

For the portable RV64 release image, a [separate Sail proof](../../../lean/sail/README.md#what-do-the-paged-abi-proofs-cover)
compares all four linked calls with the reference ABI from entry
through return. It checks the decoded bytes, page snapshots and
last-use table on success. The memory imports must provide their
specified effects and the visitor must restore all mapped bytes.
The result applies to the checked image. Other builds, general C
memory safety, vectorization and worst-case cycles remain outside
this theorem.

The [differential suite](../../../lean/check_zstd.py) checks the compiled
decoder against Lean, including size queries and P2 match lifetimes.
The [scheduled host](../../../lean/RegScript/Scheduled.lean) checks VM
reads on the same tape during execution. The [lifetime proof](../../../lean/RegScript/ExecutionSchedule.lean)
combines these reads and the match table and checks the effect of
changing just the packed schedule. The resident [C verifier](../../../interpreter/register_script.h)
takes the transmitted witness and decoded program separately. Its
[execution checks](../../../interpreter/pages.c) apply the same tape.
The caller remains responsible for decoding and checking match sources.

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

Above 128 KiB, the draft allows at most `1 + floor(D / 1024)`
blocks. The cap limits how often a stream can rebuild
tables. It can exclude otherwise valid Zstd streams. Each P2 block
must produce between 1 and 16,384 bytes of output. In both formats
each block can build at most one Huffman table, one 64-entry weight
table and three sequence tables.

An FSE distribution needs at least two nonzero symbols. Weight decoding
stops after at most 255 explicit weights. Every Huffman stream must
produce its assigned literal count and consume its bits exactly.

The [reference caller](../../../demo/p2mr_transport.py) checks physical
witness size before supplying output storage and authenticates the
decoded program. A visitor can observe tentative pages before a later
error. Discard them on failure. The [VM](../../../demo/register_validation.py)
checks execution reads on the same logical schedule. Independent
review of the acceptance rules and worst-case cost measurements
remain open.

## Reproduce

Check the study proofs from the repository root with Lean and Clang.

```sh
cd lean
lake build RegScript.Release
lake env leanchecker --fresh RegScript.Release
cd ..
```

Compare Lean with C, including encoder round trips through stock Zstd,
using Python 3.14 with `compression.zstd` and a C11 compiler.

```sh
python3 -B lean/check_zstd.py
```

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
cc -std=c11 -O2 -Wall -Wextra -Werror -Ip2mr-program-compression \
  p2mr-program-compression/z16.c \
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

## Checking the scalar build

The fast copies use constant-size `memcpy`. A compiler can use scalar
loads and stores or vector instructions. The decoder has no SIMD
intrinsics, ISA-specific headers or runtime CPU feature requirement.
To check the scalar path on AArch64 with Clang, restrict just the
decoder object to general-purpose registers. The test harness and
stock comparison library can still use their usual ABI.

```sh
clang -std=c11 -O2 -mgeneral-regs-only -fno-vectorize -fno-slp-vectorize \
  -c p2mr-program-compression/z16.c -o build/z16-scalar.o
cc -std=c11 -O2 -Ip2mr-program-compression build/z16-scalar.o \
  studies/stark/zstd16/test.c $(pkg-config --cflags --libs libzstd) \
  -o build/test-z16-scalar
build/test-z16-scalar
```

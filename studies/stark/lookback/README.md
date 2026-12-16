# LZ4 with a 16 KiB lookback and WIDEREPEAT

This experiment used LZ4 with a 16 KiB window to decode the Recursive
Stwo program. Reproduce it with RegScript at `e93dc658`. The current
draft checks a 4HALF program in the P2MR transport step before running it.
[Pinned checkout](../README.md#historical-measurements) ·
[Current Stwo replay](../../declared-deque-results.md)

The 16 KiB cache uses one quarter of the memory of the 64 KiB cache,
with nearly the same measured validation time. Its signed spend weighs
**354,555 WU**. On the same proof, the mined GSR spend weighs 370,387 WU.
The whole-leaf LZ4 prototype weighs 284,293 WU and keeps all 882,309
decoded program bytes in memory. [Stwo comparison](../README.md)

## Codec and framing

The C encoder emits LZ4 block tokens and 16-bit offsets. It searches up to
eight prior matches per token in a 64 KiB table owned by the caller. The
decoder enforces `1 ≤ offset ≤ min(16,384, bytes already produced in the
block)`. Checking the initialized history is required even before the
ring first wraps. It checks lengths before copying and requires the
compressed block to end at its declared decoded size.
[C codec](lz4.c) · [LZ4 block format](https://github.com/lz4/lz4/blob/dev/doc/lz4_Block_format.md)

The decoder can suspend in the middle of a literal or an overlapping
match. Each call returns a contiguous view into the caller's ring, with
the next call allowed to overwrite earlier bytes. The standalone decoder
can emit a 4,000,000-byte block using a 16 KiB ring. The VM uses a frame
cache as the decoder's history, so it needs no separate ring beside its
decoded frame. The lookback stays at 16 KiB for every frame size.
[Codec API](lz4.h)

The experimental verifier recognizes `OP_DECOMPRESS` (`f4`) at byte zero
of the authenticated Register Script program item under leaf version
`e8`. This selects the compressed envelope before scanning for
`SUCCESS`. An invalid envelope fails validation. If byte zero is absent
or different, the verifier reads the raw program. The decoded program
enters the ordinary walker directly, where `f4` retains its `SUCCESS`
meaning.

The marker precedes a 4-byte little-endian decoded byte count and a
one-byte base-two frame size (14, 15, or 16). Each frame has a
4-byte little-endian payload length. Bit 31 selects raw bytes. Otherwise
the payload is one independent LZ4 block with a fresh history. The
decoded frame sizes follow from the frame size and total, so only the
last frame can be short. The reader borrows the encoded witness as a
seekable span. The encoded input and decoded program each
have a 4,000,000-byte cap. The decoded cap bounds encoded instruction
positions. The work meter bounds executed instructions after loops expand.
[Frame reader](lookback_vm.inc)

## Crossing frames

Instruction positions and branch boundaries are absolute decoded byte
offsets. An instruction can straddle two frames. The reader brings a
split operand into a 520-byte scratch span, and the interpreter owns a copy
of the selected explicit-curve descriptor because it can outlive the
frame. IF can seek directly to the selected arm. REPEAT retains the
body's decoded start and end. It can revisit a resident frame immediately
or restart decompression at an indexed frame boundary. A byte encodes
the last ordinal, so `00` executes once and `ff` executes 256 times.
The structural scan visits each body once for `SUCCESS`.
[Walker integration](lookback.patch)

The first walk validates every compressed frame and scans both IF arms
and each REPEAT body for `SUCCESS`. It validates remaining frame payloads
even if an earlier marker authorizes the leaf. The second walk executes
the selected instructions and charges each frame expansion again on a
cache miss. This preserves the existing rule that a later marker can
authorize a spend whose earlier instruction would fail. Running the two
passes together in one forward walk would require different marker
semantics or retaining the program for deferred execution.

The prototype charges one unit per frame to index it, then
`ceil(encoded bytes/8) + ceil(decoded bytes/8) + sequences` each time it
expands a compressed frame. A consensus version would need to specify
the logical cache behavior used to compute that charge. A validator
could then retain more bytes for speed while applying the same debit.
The experiment uses one resident frame and roughly 1.6 KiB of frame
metadata and split-operand scratch, in addition to the interpreter's
ordinary workspace. Callers can provide a 16, 32, or 64 KiB decoded-frame
cache. The convenience wrapper used in the timing run reserves 64 KiB
on the stack and selects how much of it to use from the leaf header.
[Caller-owned cache API](lookback.h)

## Small leaves

The native verifier accepted all these spends without an annex. Each
column gives transmitted program bytes and the extra work charged by
the encoding. The SLH-DSA-SHA2-128s variants use the published 199-byte
template with the same test key, signed separately for each encoding.
The replay subtracts the work that varies with the signature.

| Leaf | Raw bytes / extra work | Whole LZ4 bytes / extra work | Framed LZ4 bytes / extra work |
| --- | ---: | ---: | ---: |
| SLH-DSA-SHA2-128s | 199 / 0 | 205 / 53 | 209 / 1 |
| One VERIFY | 3 / 0 | 8 / 3 | 13 / 1 |
| Six VERIFYs | 18 / 0 | 16 / 7 | 22 / 8 |
| 32 VERIFYs | 96 / 0 | 17 / 17 | 23 / 17 |

Each byte difference here is also the transaction weight difference.
The SLH-DSA spend weighed 8,468 WU raw, 8,474 WU with whole LZ4 and
8,478 WU with framed LZ4. Framing used a raw record for SLH-DSA and the
single VERIFY, adding ten bytes of headers and one unit of index work
in each case. For six VERIFYs the compressed payload shrank from 18 to
12 bytes, but the framed leaf still grew by four bytes.

Wallets can choose the lightest fully funded encoding before committing
to the leaf. A shorter witness also reduces the available work budget.

`python3 -B studies/stark/compression_tradeoff.py` runs the comparison.
[Published SLH-DSA layout](../../../slh-dsa-sha2-128s-script.md)

## Branch and loop stress tests

The walker caps simultaneous nesting at 32 IFs and four REPEATs. The
number of sequential controls needs no extra stack space. A control
entry keeps offsets into the decoded program, and its active range
bounds operand reads. A REPEAT back edge consumes one remaining visit.
Each executed instruction and compressed frame refill is metered, so
even four loops of 256 iterations stop when they run out of work.

All three frame sizes matched the flat Python and C verifiers for
10,000 sequential IFs and 10,000 REPEATs, and for 32 nested IFs inside
four wide REPEATs. The latter test checks that each inner loop restores
its parent's ordinal. The replay also rejects one more level of either
control, a branch-local operand reaching past its arm and an
underfunded four-deep loop.

A six-byte body with 256 visits was placed on a boundary shared by all
three frame sizes. Each visit accessed both adjacent frames. The same
program and execution counters produced different decoding costs with
one resident frame.

| Frame size | Frame decodes | Decoded bytes | Source work |
| --- | ---: | ---: | ---: |
| 16 KiB | 526 | 8,617,984 | 1,083,825 |
| 32 KiB | 518 | 16,973,824 | 2,132,349 |
| 64 KiB | 514 | 33,685,504 | 4,229,451 |

64 KiB of scratch per verifier can hold four 16 KiB frames and keep both
sides of this boundary resident. That cache layout has yet to be tested.
The wire frame size and the consensus debit schedule can be specified
independently of the memory a verifier uses. The Lean reader proof
equates bounded framed reads with contiguous program slices and
accounts for the refills charged by the single-slot cache.
[Reader and meter proofs](compression.md#verification)

## Block-scale validation

The four-work-units-per-witness-byte schedule and the weight-backed
per-input credit fund at most 16,000,000 work units per block. The
reader debits input and output byte charges before expanding a frame
and checks the sequence budget as it decodes. Compressed refills can
therefore produce at most 128,000,000 bytes per block. Compressed
input, sequence charges, indexing and VM execution use the same
budget and lower the attainable ceiling. [Work funding](../../pricing/README.md)

The stress spend fills almost a block with annex funding. Its nested
REPEAT alternates between two compressed frames, using distance-two
matches to make the current decoder copy two bytes at a time. The
experiment also tests many four-byte matches to exercise token parsing
near the work limit. All spends verify at their minimum funding and fail
with a one-byte-shorter annex. Times are medians of five checks on an
Apple M4, including fixture setup and commitment checking by the replay.

| Frame size | Long matches, decoded MB | Long matches, ms | Four-byte matches, decoded MB | Four-byte matches, ms |
| --- | ---: | ---: | ---: | ---: |
| 16 KiB | 125.37 | 96.3 | 33.62 | 56.3 |
| 32 KiB | 125.37 | 96.6 | 33.62 | 56.5 |
| 64 KiB | 125.96 | 97.8 | 33.69 | 57.7 |

These spends use 15.78–15.88 million work units. In the separate pricing
calibration, the named P-521 signature workload used nearly the same
budget and took 1.228 s on the M4. The figures characterize those
workloads. Establishing a wall-clock worst case still requires timing
mixed and late-reject blocks through the full validator on supported
hardware. [Signature calibration](../../pricing/README.md#block-scale-measurements)

## Stwo results

All rows carry the same 224,896 unframed proof and hint bytes. Overhead
subtracts that payload from the transaction weight. Annex bytes include
the annex tag. The weight and work figures use the five-byte
`WIDEREPEAT` header. The native rerun also matched the work counts
against the mined GSR verifier. The latency column retains the earlier
timing round, which used the same Core ARM SHA-256 implementation and
included script-path commitment checking across nine batches of sixteen
verifications.

| Verifier | Program bytes | Annex bytes | Total WU | Overhead WU | Prior median ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mined GSR | 144,905 | 0 | 370,387 | 145,491 | 56.349 |
| Whole-leaf LZ4-HC | 59,008 | 0 | 284,293 | 59,397 | 12.396 |
| 16 KiB frames | 123,677 | 5,588 | 354,555 | 129,659 | 19.865 |
| 32 KiB frames | 99,496 | 25,997 | 350,783 | 125,887 | 19.693 |
| 64 KiB frames | 87,274 | 36,609 | 349,173 | 124,277 | 19.714 |

Each frame size did the same 990,263 units of VM execution work as the
whole-leaf run. Frame loads produced 2,435,757 total bytes, including
re-expanding frames for the eight visits to the 94,899-byte query loop.
Source work ranged from 405,573 to 427,098 units. Larger frames reduced
the encoded weight and the work funded by the witness bytes, increasing
the annex padding. The 16 KiB frames used 5,382 WU more than
the 64 KiB frames after funding and one quarter of the frame-cache
space. [Pricing](../../pricing/README.md)

The same eight-probe encoder produced 75,748 bytes, including the
length prefix, when it used one uninterrupted 16 KiB history over the
same program. That isolates part of the cost of resetting history for
seeking. The earlier single-candidate encoder produced 98,654 bytes
under the same condition. A continuous history can improve size if
the VM can retain a loop body or resume from a saved decoder state.

### REPEAT body length and visit count

All three STARK builds use 128-byte spill cells, the same proof and
hints, and 9,491 SHA-256 calls. Short loops keep the one-byte body
length and specialize all eight queries. The unrolled build inlines
ordinary loops as well. Each row includes any annex needed to pay
for execution and frame refills.

| Frame size | Wide query loop WU | Short loops WU | Fully unrolled WU |
| --- | ---: | ---: | ---: |
| 16 KiB | 354,555 | 496,540 | 501,471 |
| 32 KiB | 350,783 | 456,537 | 455,446 |
| 64 KiB | 349,173 | 434,985 | 435,353 |

The shared body spans 94,899 decoded bytes. At 64 KiB, widening the
body-length field saves 85,812 WU over the short-loop build and brings
the spend below 400,000 WU. Both builds carry the same proof, and the
wide loop's refills still leave it cheaper to validate in work units
than the short-loop build (1,395,836 versus 1,505,735). The result is
specific to the 16 KiB lookback and independent frame histories.
[Whole-leaf alternatives](../README.md#compact-encoding-with-flat-or-minimum-count-control-flow)

For a long visit count over a three-byte `MOVE`, two nested ordinary
loops express 65,536 visits in nine decoded bytes. These measurements
use 16 KiB frames and include funding.

| Visits | Loop encoding, WU / work | Unrolled and compressed, WU / work |
| --- | ---: | ---: |
| 256 | 399 / 259 | 408 / 357 |
| 65,536 | 16,727 / 66,051 | 28,961 / 114,988 |

Unrolling 65,536 operations transmits 978 program bytes. The decoded
program is 196,608 bytes, and frame refills across both passes use
49,452 work units.
The nested loop uses a single raw frame and one unit of source work.

## P2MR program encoding

These are program-item sizes from `rs_lookback_frame`, including the
frame records and six-byte header. Each encoded item round-tripped
through the bounded decoder. The 16 KiB column uses the proposed
canonical relay encoder. [P2MR compression draft](../../../p2mr-program-compression.md)

| Script | Decoded bytes | 16 KiB frames | 32 KiB frames | 64 KiB frames |
| --- | ---: | ---: | ---: | ---: |
| Recursive Stwo regtest leaf | 144,905 | 45,342 | 38,522 | 34,950 |
| Recursive Stwo smoke-test program | 882,309 | 123,677 | 99,496 | 87,274 |
| BitVM2 Disprove, mainnet Tapscript input 0 | 3,941,840 | 367,900 | 316,059 | 290,362 |
| Synthetic Tapscript, 3,999,999 `OP_NOP`s then `OP_TRUE` | 4,000,000 | 19,305 | 17,475 | 16,560 |

The STARK smoke test expands 7.13× from canonical 16 KiB frames. The
prior whole-leaf LZ4-HC item was smaller at 59,008 bytes, giving 14.95×
against the program item and 3.11× against the complete 283,915-byte
input witness. The proposed 16× rule uses the latter denominator.
The BitVM2 script expands 10.71× with canonical frames and 13.58× with
64 KiB frames. These script-size measurements use the original
program bytes. [Stwo smoke-test results](#stwo-results) ·
[BitVM2 mainnet validation](https://www.usenix.org/system/files/conference/usenixsecurity26/sec26_prepub_woll.pdf#page=17)

The synthetic script expands 207× with canonical frames and uses no
signature operations. A block weight limit applied only to its encoded
bytes could fund hundreds of such decodes even with a 4 MB limit per
program. This motivates a separate decode bound for leaf versions with
a signature-only execution budget. [Tapscript resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

For the published transactions, extract the penultimate witness item
from input zero. For the smoke test, unpack the corresponding item
from the whole-leaf spend generated below. To reproduce each column,
feed consecutive decoded slices of the indicated size through
`rs_lookback_frame` and sum the record sizes plus six bytes.
[Stwo regtest transaction](https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/reports/spend.hex) ·
[BitVM2 Disprove transaction](https://mempool.space/tx/8ecfefd438a229c7cea10f6973f49d8bbe3a620fd557f7f2cb3658ac59510249) ·
[Frame encoder](lz4.c)

## Codec proofs and tests

The total Lean block decoder either rejects or returns exactly the
declared number of bytes, within the four-million-byte block limit.
It checks the sequence budget, and each nonfinal sequence decreases
both the unread input and the remaining output room. A valid encoder
match plan round-trips to the original bytes, including when a match
reads bytes it just copied. The match-plan proof assumes each match
describes the input bytes at its chosen offset.
[Block proof](../../../lean/RegScript/LZ4Block.lean)

For backed, disjoint decoder, input, history, and result objects, the
incremental decoder model terminates for every sequence of positive
pull limits. Its success bytes match the block decoder, and malformed
wire bytes lead to rejection. Literal copies stay in the input span.
Match copies read only initialized history, even when a memmove crosses
an overlap in the physical ring. Each successful call returns a
contiguous span that the caller consumes before the next call.
[Decoder refinement](../../../lean/RegScript/CSourceLZ4Pull.lean)

Lean checks the Clang declarations against the codec bodies modeled by
the proof. The model uses the C integer widths and the specified
effects of `memcpy`, `memmove`, and `memset`. The build checks that the
scalar kernels match their generated header. The encoder's heuristic
match search still needs a proof that every successful encode produces
a valid plan.
[Generated kernels](../../../lean/RegScript/LZ4Window.lean)

The C codec passed 300,000 libFuzzer cases with address and
undefined-behavior sanitizers. The harness feeds arbitrary compressed
bytes, varies the output size, chunk size and sequence budget, and
independently round-trips each input through the native encoder.
The lookback replay covers malformed frames, split operands,
cross-frame IF and REPEAT, and the four-million-byte cap. The Stwo run
matches the Python and C whole-leaf execution counters and checks
31,605 upstream trace assertions.
[Codec tests](codec_test.c) · [Fuzz harness](codec_fuzz.c)

## Reproduce

```sh
python3 -B lean/generate_lz4_window.py --check
(cd lean && lake build RegScript.CSourceLZ4Pull && \
  lake env leanchecker --fresh RegScript.CSourceLZ4Pull)
mkdir -p build
cc -std=c11 -O2 -Wall -Wextra -Werror -I interpreter \
  studies/stark/lookback/lz4.c studies/stark/lookback/codec_test.c -o build/lz4-test
build/lz4-test
clang -std=c11 -O1 -g -fsanitize=fuzzer,address,undefined -I interpreter \
  studies/stark/lookback/lz4.c studies/stark/lookback/codec_fuzz.c -o build/lz4-fuzz
build/lz4-fuzz -runs=300000 -max_len=65536
python3 -B studies/stark/lookback_replay.py /path/to/gsr-stark-verifier \
  --diagnostic /path/to/differential.json --refill-bench --repeat-tradeoff \
  --out build/stwo-lookback
python3 -B studies/stark/native_bench.py \
  /path/to/gsr-stark-verifier /path/to/gsr-source /path/to/gsr-build \
  --lookback build/stwo-lookback --out build/stwo-lookback/native.json
```

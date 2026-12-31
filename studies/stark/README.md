# Recursive Stwo in Register Script

For the original 224,896-byte proof and hints, the current RegScript
verifier uses a 106,243-byte program and a **5,831-byte** compact
Zstd item. The GSR macro program for the same proof would use a
15,271-byte item under the same framing. Both the C and Python
RegScript interpreters verify the proof with 38,566 bytes of memory
slots. The 22 cursors use separate fixed storage and start at age zero
without an initialization charge.

The batched verifier groups its setup calls in one `BATCH`. A second
`BATCH` fills a zero-argument routine that handles one query. A short
`REPEAT` in main calls this routine once per query and supplies the
ordinal to the nested calls.
[Current replays, timings, and memory](../declared-deque-results.md)

The earlier result-tape verifier used a 74,720-byte program. The raw
spend weighed 300,007 WU. With a 6,054-byte 4HALF stream, the spend
weighed 231,340 WU. The native execution timings for that version use the
authenticated, decoded program.
[Fixed-word routine replay and measurements](routines/release.md)

## Historical measurements

The remaining tables and commands use the earlier ScriptNum ISA. The
flat compiler and its compressed, streaming and WIDEREPEAT variants
are preserved at the revision where these experiments ran. From the
current repository root, create a separate checkout once and run the
historical commands from its root. Use an absolute path to the
upstream GSR fixture when working across the two checkouts.

```sh
git worktree add --detach build/stwo-archive e93dc658776461b385918cf1ee5e535a7bd10746
cd build/stwo-archive
```

**RegScript routines verify the original recursive Stwo proof in a
7,740-byte program item.** Optimized macro GSR takes 24,619 bytes
with the same P2MR byte grammar. The corresponding transactions weigh
233,025 and 250,067 WU. Both carry the original 224,896 bytes of
proof and hints. The RegScript result tape peaks at 380,105 bytes.
[Compiler, memory costs and matched native runs](routines/schedules.md)

**Applying the byte grammar to the earlier RegScript compilation
brings the same recursive Stwo proof to 268,298 WU
and 9.074 ms, against 269,825 WU and 12.550 ms for optimized macro
GSR on the same Apple M4.** This experiment uses the common P2MR
decoded-program commitment, runs both TapLeaf checks and retains the
decoded program for execution. With the grammar on both sides, the
250,067-WU GSR spend is 18,231 WU lighter than this earlier compilation.
[Wire format, matched native runs and common-transport comparison](transport/README.md)

**For the earlier bounded-memory `OP_DECOMPRESS` leaf, we chose 16 KiB frames with
`WIDEREPEAT`.** This configuration uses one quarter of the 64 KiB
frame cache, with nearly the same measured validation time (19.9 ms
versus 19.7 ms in the prior timing round) and a funded spend of
354,555 WU versus 349,173 WU.
[Frame-cache comparison](lookback/README.md#stwo-results)

RegScript verifies the proof and hints from the mined GSR Recursive Stwo
spend. When keeping the entire 882,309-byte decoded program in memory
is acceptable, whole-leaf LZ4 with `WIDEREPEAT` gives a spend of
**284,293 WU**, 23.2% below mined GSR. The prior timing
round measured 12.40 ms for whole-leaf LZ4 and 56.35 ms for GSR on
the same machine. The whole-leaf spend needs about 3.95 work units per
witness byte after the 656-unit base credit. The draft funds four.

The separate 64 KiB-target streaming experiment retains one replayable
query body and needs a 94,904-byte decode buffer. Its one-pass build
weighs 299,542 WU. The two-pass build preserves the draft's
whole-program `SUCCESS` scan.
[Native timing](#native-timing-against-gsr) ·
[Streaming measurements](#streaming-benchmark)

With the current last-ordinal encoding, ordinary whole-leaf LZ4 also
fits an unrolled verifier at 366,446 WU. The 16 KiB-lookback framed
decoder needs a wide query body to fit under 400,000 WU in the three
tested frame sizes. The matched comparison separates that 94,899-byte
body from the eight-visit count. [Framed REPEAT measurements](lookback/README.md#repeat-body-length-and-visit-count)

## Historical draft baseline

The prototype verifies the proof bundle from the upstream mined Recursive
Stwo spend. It carries the same 224,896 proof and hint bytes in one
Register Script stream. The compiler takes the frozen GSR profile as
input and generates bytecode independently of the proof. The leaf checks
the original transcript, Merkle paths, arithmetic and delegated
obligations. The RegScript measurement uses a one-input, one-output,
depth-zero P2MR transaction and the earlier draft instructions and
one-unit-per-byte allowance. [Frozen GSR profile][profile] · [Mined GSR spend][spend] ·
[Register Script draft](../../register-script.md)

| Measurement | GSR | RegScript, 256-byte spill cells | RegScript, 32-byte spill cells |
| --- | ---: | ---: | ---: |
| Program bytes | 144,905 | 1,604,249 | 1,691,365 |
| Proof and hint bytes | 224,896 | 224,896 | 224,896 |
| Whole transaction weight | 370,387 WU | 1,829,536 WU | 1,916,652 WU |
| SHA-256 invocations inside the verifier | 9,491 | 9,491 | 9,491 |
| RegScript work used / available | — | 1,277,879 / 1,829,729 | 937,081 / 1,916,845 |
| GSR varops used / available | 1,399,895,948 / 3,703,870,000 | — | — |

The Python and C RegScript interpreters accept both versions and reject
13 malformed cases in each. The cases change proof data, nonces, hint
encodings, stream length or a fixed circuit commitment. A separate
diagnostic program also passes the upstream native trace's 31,605
intermediate checks in both interpreters. The measured spending leaf
omits those diagnostics. [Upstream GSR measurements][cost] ·
[Replay code](replay.py)

The smaller compiled leaf is about **4.94×** the GSR spend's weight.
Both RegScript transactions fund their own execution with no annex.
They exceed the 400,000-WU standard transaction limit. With this
transaction's base size, a 400,000-WU version would fund 400,193
RegScript work units. The lowest-work version measured here spends
937,081. The RegScript weights come from serialized transactions and
interpreter replays. The GSR weight comes from the saved mined spend.
[Upstream regtest result][regtest]

GSR shares 128 function bodies across 26,625 invocations. The port emits
the verifier's arithmetic and hash operations at each site and uses
counted loops to move consecutive spill cells. M31 multiplications use
64-bit `MUL`, then fold the product at bit 31 and conditionally subtract
the modulus. The 256-byte-cell build uses 373,364 program bytes for
register setup and spills. Packing reduces the number of stack cells, and
fetching a packed cell charges for its full length. Reducing cell size
from 256 to 32 bytes cuts work by 27% at the cost of 87,116 program bytes.
These measurements characterize this lowering of the pinned proof.
[Compiler](stwo.py) · [Register Script work tariff](../../register-script.md#work-accounting)

## What a spill cell is

RegScript has 15 named registers. A *spill cell* is an ordinary result-stack
item that the compiler uses to keep intermediate values after reusing
their registers. The Stwo compiler packs several values into an item,
such as 32 four-byte field words in a 128-byte cell. It later uses
`PEEK` to copy the item into a register and `SLICE` to recover the word
it needs. The compiler caches the most recently fetched cell. Larger
cells save stack entries, while fetching them charges for more bytes.
These cells are built and discarded during validation.
[Pack and reload code](stwo.py)

## Reproduce

Use the GSR repository at `a10f734e3df355d4db4c45fb9c42f25bc0b50c9c`.
The ordinary replay extracts the proof and hint bytes from its checked-in
`reports/spend.hex`. It requires Python and, for differential execution,
the local C interpreter library.

The tables record the work allowance used for each measurement. The
archived replay uses a base credit of 656. The 284,293 WU compressed spend
costs 1,120,760 work units and leaves 15,556.
[Current work schedule](../pricing/README.md)

```sh
make -C interpreter build/libregister.so
python3 -B studies/stark/replay.py /path/to/gsr-stark-verifier \
  --c-library interpreter/build/libregister.so --out build/stwo-comparison
```

Use `--page-bytes 32` to reproduce the smaller-cell build. Omit
`--c-library` for a Python-only run. `--out` writes the leaf bytes, the
serialized spend and the JSON measurement under the given directory.

For the independent intermediate checks, run
`cargo run --locked -- differential-reference` in the upstream
`recursive-stwo` directory with its pinned Rust toolchain. Pass the
resulting `build/differential.json` to the replay as `--diagnostic`.
[Native reference command][native]

## Counted loops

With the original instruction encoding, the compiler groups adjacent
fixed-width witness reads. One loop reads each word and performs the
field range check where required. A single stack-group `JOIN` packs
the batch into a spill cell in stream order. At 256-byte spill cells this
saves 80,197 program bytes and 166,207 work units over the first port.

The eight final query blocks have the same operations and dependencies
after renaming their local values. The compiler verifies that equivalence
before folding the blocks. Every iteration keeps the global verifier
state and selects its own transcript-derived query position and committed
expected digest by ordinal. It consumes the same witness bytes in the
same order and uses the same 9,491 SHA-256 calls over the complete spend.

The shared query body is 94,899 bytes with 128-byte spill cells. The draft
`REPEAT` encodes an inline body length in one byte. The local experiment
uses `0x51` with a three-byte little-endian body length and a separate experimental
leaf version, `0xea`. Both use a one-byte inclusive last ordinal and
the same nesting limit and tariff. Each query executes earlier checks
before later ones, and every iteration begins with the same read-only
prefix stack layout.
The experimental Python and C interpreters are built in a temporary
tree. [Wide REPEAT draft](../../register-script-widerepeat.md) · [Experimental encoding](wide-repeat.patch)

| Build | Spill cell B | Program B | Transaction WU | Work units used |
| --- | ---: | ---: | ---: | ---: |
| Original RegScript port | 256 | 1,604,249 | 1,829,536 | 1,277,879 |
| Draft VM with read loops | 256 | 1,524,052 | 1,749,339 | 1,111,672 |
| Draft VM with read loops | 128 | 1,546,106 | 1,771,393 | 983,006 |
| Experimental VM with read and query loops | 128 | 882,309 | 1,107,596 | 990,263 |
| Experimental VM with read and query loops | 224 | 870,958 | 1,096,245 | 1,090,299 |
| Experimental VM with read and query loops | 32 | 931,792 | 1,157,079 | 929,468 |

At matched spill widths, the query loop removes 43% of the program
bytes and adds about 0.7% to execution work. The lightest experimental
transaction is 2.96× the GSR weight and has 3,293,825 work units left
under the current schedule. The 128-byte default has 3,439,265 work
units left. Compression brings the weight down in the next comparison.

A macro body can become a loop when the compiler can group its uses
into a common ordered schedule, including any varying inputs. The final
queries give one such schedule. Interleaved calls to different routines
can be regrouped only where the value dependencies and witness reads
permit it. Otherwise a loop encoding needs a per-iteration selector or
some inline copies. The query loop uses lexical control flow with
ordinal-indexed data.

Both interpreters pass the fixture and the same 13 negative cases for
each measured loop build. The wide-loop diagnostic uses 32-byte spill
cells and checks all 31,605 native intermediate values through the
folded query body.

```sh
python3 -B studies/stark/replay.py /path/to/gsr-stark-verifier \
  --read-loops --c-library interpreter/build/libregister.so

python3 -B studies/stark/wide_replay.py /path/to/gsr-stark-verifier \
  --diagnostic /path/to/gsr-stark-verifier/recursive-stwo/build/differential.json \
  --out build/stwo-wide-query
```

## A compressed leaf below the GSR weight

The experimental compressed RegScript spend weighs **284,293 WU**. It
saves **86,094 WU (23.2%)** against the mined GSR transaction with the
same 224,896 proof and hint bytes and no annex. It expands to exactly
the 882,309-byte wide-loop program from the 128-byte spill-cell build.
The repeated query is still one counted loop. [GSR measurements][cost]

| Measurement | GSR | Compressed RegScript experiment |
| --- | ---: | ---: |
| Program carried by the transaction | 144,905 B | 59,008 B |
| Whole transaction weight | 370,387 WU | 284,293 WU |
| Validation allowance | 3,703,870,000 varops | 1,136,316 RegScript work units |
| Metered validation | 1,399,895,948 varops | 1,120,760 RegScript work units |
| Unused allowance | 2,303,974,052 varops | 15,556 RegScript work units |

The leaf uses the wide counted-loop encoding, a length-prefixed LZ4
block and an experimental allowance of `656 + 4 × serialized witness bytes`.
The P2MR commitment authenticates the encoded program. The decoder
bounds expansion to 4,000,000 bytes, charges for input and output before
allocating, and charges each sequence before decoding it. The debit is
`ceil(encoded bytes/8) + ceil(decoded bytes/8) + sequences`.
The measured expansion costs 130,497 units and the original execution
costs 990,263. Back-references copy bytes before the instruction scan. The VM
executes the decoded program.
[Experimental decoder](compressed_vm.inc) · [Compressed leaf patch](compressed.patch)

The adopted schedule funds four units per serialized witness byte plus
the base credit. This execution dispatches 363,247 instructions and
performs 16,278 SHA-256 compression blocks.
[Work schedule and block-scale calibration](../pricing/README.md)

The Python and C experimental interpreters pass the original fixture,
17 negative cases and the separate 31,605 native intermediate checks.
The 284,293 WU is a measurement of the serialized fixture against the
weight limit. The compressed leaf and allowance are local prototype
rules.

```sh
python3 -B studies/stark/wide_replay.py /path/to/gsr-stark-verifier \
  --compressed \
  --diagnostic /path/to/gsr-stark-verifier/recursive-stwo/build/differential.json \
  --out build/stwo-compressed
```

The experiment uses liblz4 with high-compression level 12. Several valid
encodings can decode to the same program, and each valid encoding has
one deterministic decoding. The spender chooses the encoding and
commits to those bytes. That choice affects the spend weight and the
decode charge. The reference and C decoders run independently of liblz4.

## Compact encoding with flat or minimum-count control flow

The compiler can specialize the query ordinal ahead of time and inline
every repeat body before compression. The flat experiment rejects
`REPEAT` at an instruction boundary in both interpreters. Another mode
keeps only the draft's 255-byte repeat bodies and requires each
executed loop to have at least eight visits. The wide variant can
also enforce that minimum. All runs use the original proof and hints
and the same experimental four-unit allowance per witness byte.

| Decoded control flow | Matches | Spill cell B | Program B carried | Transaction WU | Decode + execute work |
| --- | --- | ---: | ---: | ---: | ---: |
| Wide, minimum 2 | LZ4 | 128 | 59,008 | 284,293 | 1,120,760 |
| Wide, minimum 8 | LZ4 | 128 | 59,027 | 284,312 | 1,117,769 |
| Short, minimum 8 | LZ4 | 96 | 139,648 | 364,935 | 1,208,120 |
| Flat | LZ4 | 96 | 141,159 | 366,446 | 1,213,273 |
| Short, minimum 8 | Long | 128 | 73,653 | 298,940 | 1,189,714 |
| Flat | Long | 128 | 74,030 | 299,317 | 1,194,281 |

With stock LZ4, the loop-free transaction already beats 370,387 WU
by 3,941 WU. The eight similar query blocks are farther apart than
LZ4's 65,535-byte match window. The long codec reserves an otherwise
invalid zero distance to introduce a 24-bit back-reference distance.
The same 4,000,000-byte decoded size cap bounds the new distances.
The flat version with long matches decodes 1,606,449 bytes and
finishes with 2,131 work units to spare under the current credit. Its byte copies execute in
the decoder, before the VM sees the linear program.

Requiring eight visits reduces the wide build's ordinary repeat sites
from 1,292 to 160. The eight-query loop still qualifies. Compressed
weight changes by 19 WU and the measured work drops by 2,991 units.
With short bodies and matched long encoding, the minimum-eight build
saves 377 WU over the flat version. The lower count bound is a
restriction on executable loops. The existing tariff already charges
every visited instruction. A separate minimum work reserve at loop
entry would affect when validation can fail and would need its own
accounting rule.

Both interpreters reject a loop in the flat mode and reject a seven-visit
loop in the minimum-eight mode. The flat versions pass 31,605 native
intermediate checks. The draft's one-unit allowance still leaves these
transactions underfunded.

```sh
python3 -B studies/stark/wide_replay.py /path/to/gsr-stark-verifier \
  --compressed --repeat-mode flat --long-matches --out build/stwo-flat-long

python3 -B studies/stark/wide_replay.py /path/to/gsr-stark-verifier \
  --compressed --repeat-mode short --minimum-repeat 8 --long-matches \
  --out build/stwo-short-min8
```

Use `--page-bytes 96` and omit `--long-matches` for the stock LZ4 flat
or short build. Use `--minimum-repeat 8` with the default wide mode
to reproduce the wide minimum-eight row.

## Fixed-width literal and copy records

A dependency-free codec starts with the expanded size as a little-endian
32-bit integer. Every record starts with a little-endian 16-bit word.
The low 15 bits give a nonzero byte count. A clear high bit means the
next bytes are literals. A set high bit means the next three bytes give
a little-endian backward distance. Copies advance one byte at a time,
so a copy can reuse bytes it just wrote. [C decoder](compressed_vm.inc)

The decoder caps expansion at 4,000,000 bytes and requires the records to
produce exactly the declared length. It charges
`ceil(encoded bytes/8) + ceil(decoded bytes/8) + records`. The Python
encoder uses the same greedy match search as the long-match experiment.

| Decoded control flow | Program B carried | Transaction WU | Decode + execute work | Work left |
| --- | ---: | ---: | ---: | ---: |
| Wide | 89,990 | 315,277 | 1,129,107 | 131,145 |
| Flat | 92,202 | 317,489 | 1,202,531 | 66,569 |

The flat spend is 14.3% lighter than the mined GSR spend and costs
18,172 WU more than the flat long-match experiment. It uses the same
proof and hints and executes without `REPEAT`. Both builds pass the
31,605 native intermediate checks in Python and C with the experimental
four-unit allowance per witness byte. The flat build rejects 23
negative cases, including malformed records and a decoded `REPEAT`.

```sh
python3 -B studies/stark/wide_replay.py /path/to/gsr-stark-verifier \
  --compressed --repeat-mode flat --copy-records \
  --diagnostic /path/to/gsr-stark-verifier/recursive-stwo/build/differential.json \
  --out build/stwo-copy-flat
```

## Streaming instruction sources

With inline `REPEAT`, the interpreter advances a cursor through the
bytecode and returns to the start of the same body on each iteration.
The body occupies one span of bytes, even when it executes eight times.
The whole-leaf compression experiments expand into a buffer before that
walk. The wide build still has one copy of the query body in that
buffer. [Repeat execution](../../interpreter/verify.c) ·
[Experimental decoder](compressed_vm.inc)

- **Compact instruction encodings.** Short forms for frequent
  instructions and operands can be read at dispatch. Each loop
  iteration starts from the same encoded offset. This needs no
  decompressed body buffer and preserves the existing cursor model.
- **Independent compressed blocks.** Keep the control-flow boundaries
  explicit and reset compression history at each block boundary.
  Expand a block when needed. For a hot loop, keep its expanded body
  in bounded scratch space so subsequent iterations run over the same
  bytes. A loop can also restart its decoder each time to save memory
  at the cost of paying for decompression on every visit. Block resets
  reduce the matches available to the encoder.
- **A bounded-window byte stream.** A forward reader for the flat leaf
  could pull instructions from LZ4 using up to 65,535 bytes of history.
  The fixed-width records can use the same approach with a distance cap.
  Keeping the long-distance matches can require history up to the
  expanded size limit. To revisit a loop, retain its body or save the
  decoder state needed to restart it.

The draft's `SUCCESS` scan sees both conditional arms and visits each
loop body once before ordinary execution. A two-pass decoder can do
that scan in bounded space and then restart for execution. A single
pass can scan and execute each block as it arrives if the leaf rejects
`SUCCESS` markers. [Draft scan rules](../../register-script.md#scan-for-success)

An independent-frame reader limits the LZ4 lookback to 16 KiB and
preserves the two-pass semantics. Instructions and wide-loop bodies
can cross frames, and last ordinals `00` through `ff` encode one through
256 visits.
[16 KiB lookback experiment](lookback/README.md)

### Streaming benchmark

The benchmark splits the same compiled verifier at top-level
instruction boundaries. A four-byte frame header gives the payload
size and selects raw bytes or a length-prefixed LZ4 block. Compression
history resets at each frame. The decoder reuses one buffer and reads
raw blocks directly from the witness. A wide `REPEAT` stays
in one block, so all eight query iterations execute from the same
bytes. The reported peak counts the decode buffer and excludes the
encoded input, witness stream, and VM workspace.

The target block size can be exceeded by a single instruction such as
the wide `REPEAT`. The decoder caps each block at 512 KiB and total
expansion at 4,000,000 bytes. The larger per-block cap accommodates
the diagnostic loop. The two-pass leaf meters each decode separately.
The one-pass leaf expands a block once, scans it, and then executes it.
Both experimental leaves omitted the former `SIGSITE` instruction,
whose layout calculation could reference the entire program.
[Streaming decoder](streaming_vm.inc) · [Replay](streaming_replay.py)

The earlier timing round used interleaved batches on an Apple M4
with the shared ARM SHA-256 backend. The work column reports surplus
or shortfall under the current four-unit allowance and 656-unit credit.

| Design | Target block KiB | Transaction WU | Peak decode B | Prior median ms | Work left at four |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mined GSR | — | 370,387 | — | 39.059 | — |
| Whole-leaf LZ4, wide loop | — | 284,293 | 882,309 | 7.960 | 15,556 |
| Whole-leaf long-match, flat | — | 299,317 | 1,606,449 | 9.177 | 2,131 |
| One pass, wide loop | 64 | 299,542 | 94,904 | 7.963 | 72,617 |
| One pass, wide loop | 32 | 313,495 | 94,904 | 7.982 | 124,812 |
| Two passes, wide loop | 64 | 299,542 | 94,904 | 8.094 | −61,815 |
| Two passes, wide loop | 24 | 320,336 | 94,904 | 8.180 | 10,837 |
| One pass, raw wide loop | 64 | 379,727 | 65,536 | 7.940 | 410,076 |
| One pass, flat | 64 | 408,237 | 65,536 | 9.416 | 399,256 |

At the 64 KiB target, the extra decode for the whole-program scan leaves
the two-pass build 61,815 work units short at four units per witness
byte. A 24 KiB target carries 20,794 WU more and funds both passes at
that rate. Smaller blocks trade compression for witness-funded work.
The one-pass build at 32 KiB also grew in weight, and the indivisible
query loop kept the peak buffer at 94,904 bytes.

Keeping the wide loop raw reduces peak decode storage to 65,536 bytes
and increases weight to 379,727 WU. Making the program flat with 64 KiB
blocks weighs 408,237 WU. The copies between distant query bodies that
benefited the earlier flat long-match codec are unavailable across
these block boundaries.

Both Python and C pass the original proof for every streaming build.
The earlier streaming run also passed the 31,605 intermediate checks.
Negative cases cover
split instructions, malformed framing, and the one-pass `SUCCESS`
rule. The streaming runs use five work units per witness byte so the
same allowance admits every variant.

```sh
python3 -B studies/stark/streaming_replay.py /path/to/gsr-stark-verifier \
  --diagnostic /path/to/gsr-stark-verifier/recursive-stwo/build/differential.json

python3 -B studies/stark/native_bench.py \
  /path/to/gsr-stark-verifier /path/to/gsr-bitcoin /path/to/gsr-build \
  --streaming build/stwo-streaming --out build/stwo-streaming/native.json
```

## Native timing against GSR

The earlier CompactSize-body spends were timed on one Apple M4 using the GSR interpreter
at the mined revision `d2799052604eb138c5a79acf88514a0c8b07f4ef`
and the C RegScript prototype. Both used Core's ARM SHA-256 backend.
The timed section starts from a parsed transaction and includes
script-path commitment checking, metering and RegScript decompression.
The RegScript workspace is preallocated. Nine interleaved batches
each averaged 16 verifications per variant.

| Verifier | Transaction WU | Median ms per input | Batch range ms | Meter used |
| --- | ---: | ---: | ---: | ---: |
| Mined GSR | 370,387 | 38.779 | 38.297–38.886 | 37.8% |
| Compressed RegScript with wide loops | 284,295 | 7.838 | 7.720–7.848 | 98.6% |
| Compressed RegScript without loops | 299,317 | 8.983 | 8.921–9.017 | 99.8% |

Both verifiers perform 9,491 SHA-256 calls. The GSR trace reports
763,003 executed opcodes. The wide and flat RegScript VMs dispatch
363,247 and 360,791 instructions, respectively. These counts reflect
each instruction set and lowering. The timings measure whole validation
on this fixture. They leave individual cost attribution and worst-case
pricing open.

The pinned GSR meter charges every logical opcode, with a base of
1,250 varops for most operations and higher base charges for some
operations. `OP_INVOKE` pays 4,000 plus three varops per invoked body
byte, and the instructions in the body are charged as they execute.
`OP_SHA256` pays its base plus 50 varops per input byte. GSR funds
10,000 varops per eligible transaction weight unit. RegScript uses a
different tariff, with one unit per dispatch and extra debits for
operand traversal, copies and SHA-256 blocks. The compressed experiment
funds four units per serialized witness byte plus 571. Budget utilization
describes the headroom each tariff gives this fixture.
[Pinned GSR tariff][gsr-tariff] · [Pinned GSR interpreter][gsr-interpreter] ·
[RegScript work tariff](../../register-script.md#work-accounting)

To reproduce, generate `build/stwo-compressed/spend.hex` and
`build/stwo-flat-long/spend.hex` with the commands above. Build
`bitcoin-util` from a checkout of the mined GSR revision, then pass that
source directory and CMake build directory to the benchmark.

```sh
cmake -S /path/to/gsr-bitcoin -B /path/to/gsr-build \
  -DBUILD_DAEMON=OFF -DBUILD_CLI=OFF -DBUILD_UTIL=ON -DBUILD_TESTS=OFF \
  -DENABLE_WALLET=OFF -DENABLE_IPC=OFF -DCMAKE_BUILD_TYPE=RelWithDebInfo
cmake --build /path/to/gsr-build --target bitcoin-util --parallel

python3 -B studies/stark/native_bench.py \
  /path/to/gsr-stark-verifier /path/to/gsr-bitcoin /path/to/gsr-build \
  --out build/stwo-native-bench/report.json
```

## RISC Zero with a chained coefficient commitment

The existing RISC Zero fixture hashes a 10,544-byte DEEP coefficient
vector as one message. The draft used in this trial limited `HASH` to
1,024 input bytes. The current [`SHA256STREAM`](../../register-script-introspection.md#streaming-sha-256)
can hash the original message across calls. The trial splits the same
canonical little-endian Montgomery words into 976-byte chunks and a
shorter final chunk. It starts
from `SHA256(tag || LE32(length) || LE16(chunk size))` and updates
`state = SHA256(state || chunk)`. The versioned tag includes a final
zero byte and binds this hash format to the DEEP commitment.
[Commitment code](risc0_chain.py) · [RISC Zero reference verifier][risc0]

Four bounded reads provide the next chunk for each vector `HASH`. The
70-byte fragment performs 11 hashes and 173 SHA-256 compressions,
compared with 165 compressions for the original single message. It
uses 274 RegScript work units with the fixture digest check. An
86-byte variant retains the coefficients for later arithmetic in 22
stack cells and uses 1,659 work units including the digest check.
Both run under the draft interpreter. The full verifier still needs
canonical field checks when it consumes these coefficients.

The protocol change belongs at the commitment to `coeff_u` in the
prover and native verifier, before FRI batching. A distinct receipt
profile must select the same hash format in both. The prover writes
the same coefficients, commits the chain digest and produces the
subsequent FRI data and query openings using the resulting challenges.
Witness preparation derives its DEEP quotient hints from that
transcript. The VM uses the final state as the digest absorbed into
Fiat–Shamir. [RISC Zero prover][risc0-prover] ·
[RISC Zero native verifier][risc0-verifier]

The original seal passes the original verifier. Replacing just the
coefficient commitment keeps the earlier DEEP point and changes the
FRI mix. The first query moves from 825,862 to 1,046,265, and the
existing seal fails its opening checks. The measurement covers the
commitment and transcript transition. A full RISC Zero spend requires
a newly generated seal and integration with the remaining verifier.

```sh
python3 -B studies/stark/risc0_chain.py /path/to/gsr-stark-verifier \
  --c-library interpreter/build/libregister.so --out build/risc0-chain/report.json
```

## Conclusion

Widening the `REPEAT` body and compressing the leaf made this RegScript
verifier smaller and faster than GSR on the original proof. Even the
fixed-width literal-and-copy format with `REPEAT` disabled came in at
317,489 WU, 14.3% below GSR. Spenders can choose the compression
encoding that suits them, with deterministic decoding of the bytes
they commit to.

The main remaining gap on this fixture is work accounting. Four work
units per witness byte are enough to run the compressed RegScript
experiments. With its current tariff, GSR could lower its funding rate
from 10,000 to 3,780 varops per weight unit and this proof would still
pass. To compare the two limits fairly, calibrate both to the same
worst-case block validation target and measure dispatch, hashing,
copying and decompression under that target.

Independent blocks preserve the fast inline loop path with about a
ninth of the full decoder's buffer in the wide-loop build. The
choice on this proof is between decoding each block again to preserve
the whole-program `SUCCESS` scan and decoding once under a leaf rule
that rejects those markers.

[profile]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/profiles/bws-v1.json
[spend]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/reports/spend.hex
[cost]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/reports/cost-report.json
[regtest]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/reports/regtest-acceptance.json
[native]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/crates/gsr-verifier/src/main.rs
[risc0]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/risc0-succinct/tools/reference.py#L243-L245
[risc0-prover]: https://github.com/risc0/risc0/blob/v3.0.6/risc0/zkp/src/prove/prover.rs#L224-L250
[risc0-verifier]: https://github.com/risc0/risc0/blob/v3.0.6/risc0/zkp/src/verify/mod.rs#L289-L309
[gsr-tariff]: https://github.com/jmoik/bitcoin/blob/d2799052604eb138c5a79acf88514a0c8b07f4ef/src/script/varops.h
[gsr-interpreter]: https://github.com/jmoik/bitcoin/blob/d2799052604eb138c5a79acf88514a0c8b07f4ef/src/script/interpreter.cpp#L2376-L2427

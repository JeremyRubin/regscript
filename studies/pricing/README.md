# Register Script work pricing

## Bitcoin Core SHA-256

Use `bench-core` for new SHA-256 pricing measurements. It links the
[pinned Bitcoin Core sources](../../interpreter/vendor/bitcoin-core/README.md)
into the C benchmark with a [C++20 adapter](../../interpreter/bench_core.cpp).
The native curve backend still requires libcrypto and libsecp256k1.
From the repository root, build both benchmarks in a fresh directory.

```sh
make -C interpreter BUILD=build/pricing CC=clang CXX=clang++ CFLAGS=-O3 bench-core bench
b=interpreter/build/pricing/regscript_bench_core
"$b" --sha256
python3 -B studies/pricing/packed.py "$b" --traversal
python3 -B studies/pricing/signed.py "$b"
```

Record the output of `--sha256` alongside timings. Bitcoin Core selects
the implementation and runs its self-test before timing starts. The build
enables runtime dispatch on ARM64 and x86-64. For the standard C++ path,
use `CORE_SHA_ARCH=standard` with a separate `BUILD` directory. For cross
builds, set `CORE_SHA_ARCH` to the compiler target architecture. Use
`regscript_bench` in the same directory to repeat the OpenSSL measurements.

The adapter follows the P2MR integration's `Digest` and `Chain` callbacks.
It streams nonempty spans through `CSHA256`, then copies the prepared
prefix for each chain round. The transaction harness and explicit curve
code also use `CSHA256` for calls to `sha256_segments`. The OpenSSL build
uses the portable C implementation for those calls.

The signed replay checks balances, dispatches, hash calls and compression
blocks against Python. It uses the repository's [one-input transaction
host](../../web/wasm/one_input_host.h) and native signature adapters.
Bitcoin Core's transaction caches, script engine and block validation
are outside the measurement. The OpenSSL studies below retain their
original build instructions.

### Core timings on Apple M4

At `a20a5440`, Apple Clang 16.0.0 with `-O3` selected
`arm_shani(1way;2way)`. All [69 traversal programs](core-traversal.csv)
and [56 signed spends](core-signed.csv) matched their expected balances.
Both tables report five-sample medians. The traversal runner times
eight warm verifications per sample. The signed runner measures the
first verification separately and records its warm iteration count.

A separate comparison shuffled backend order on the same inputs and
calibrated each batch to roughly 2 ms. Each entry is the median of
five warm samples in nanoseconds per operation. The first
four rows divide verification time by 256 instructions. Each `CHAIN`
or `PATH` entry covers the entire instruction including its inner loop.
The final two rows time one complete signed verification.

| Workload | Core, accelerated | OpenSSL build | Core, standard C++ |
| --- | ---: | ---: | ---: |
| HASH, one byte | 51 | 54 | 179 |
| HASH, 64 one-byte segments | 414 | 727 | 658 |
| CHAIN, eight one-byte prefix segments, 255 rounds | 10,594 | 9,609 | 42,238 |
| PATH, 127 parents, 16-byte nodes | 9,688 | 9,344 | 41,555 |
| FIPS 205 | 118,353 | 117,214 | 449,500 |
| WOTS-08 | 78,480 | 82,385 | 312,571 |

The accelerated Core build saved time on fragmented HASH inputs.
On this machine the two accelerated builds were within 1% on FIPS
205. The signed harness also changes the transaction hash provider
between builds. These measurements do not bound other CPUs or hosts.

## Current packed leaf

The [work schedule](../../register-script.md#work-accounting) charges
each input against its own allowance. Excess declared compute adds to
effective weight. The following studies measure the default native
build on Apple M4. Each uses complete verifications, including setup.
An individual row reports the time per charged tick for that workload.

| Workloads | Coverage |
| ---: | --- |
| [459](#packed-instruction-baseline) | Register and inline memory operations, arithmetic, cached signature digest and reductions |
| [93](#packed-replay-and-additional-operations) | Word conversion, slices, digits, comparisons and queues |
| [35](#stream-write-and-control-charges) | Stream loads, writes and control flow |
| [69](#vector-traversal-indexed-hashing-and-batch-calls) | Constants, scalar and grouped vectors, hash loops, paths and batch calls |
| [18](#indexed-reads-across-the-arena) | Memory access order and working sets up to 520,000 bytes |
| [54](#signed-transaction-replay) | Signed transaction verification with native cryptography |

The first five suites total 674 programs. Repeat runs and changes
of hashing backend do not count as additional programs. The signed
suite predates the two quine examples and the shorter SHRINCS
programs in the [size study](../program-sizes.csv).
The results characterize this implementation and machine. They do
not establish portable upper bounds.

The [portable C study](policy-loops.md) measures full truth scans,
early exits and unequal byte strings in 39 programs. Dispatch now
covers NOT, VERIFY, BOOLAND, BOOLOR, XOR, AND, OR, INVERT and BYTEREV.
The recorded comparisons use the prices at the time of measurement.
Run `packed.py --policy` with a rebuilt verifier for current receipts.

The current `packed.py` uses the three-byte ALU encoding. Its default
`MOVE` rows measure single-source `JOIN`, which costs one dispatch.
The `JOIN` rows append an empty second source to exercise the vector
path at the same output size. In `--traversal`, the one-scalar case
also uses the copy path, while a single group selector still pays for
traversal. The published CSVs retain the encodings and prices used
when they were recorded.

## Transaction reads, bank operations and SHA-256

The [native study](extensions.md) measures individual dispatches
of TRIM, TXGET, LOADPATH, PATH TAPBRANCH, JOIN and SHA256STREAM. It
compares raw and framed vectors, portable C and Bitcoin Core SHA-256,
and fixed and varying transaction indices. Every `TXGET` now costs
one tick, including a 520-byte script. With [nearly a full block’s
allowance](extensions.md#block-validation-budget), cycling through
256 such outputs took 329 ms of CPU time.

## Historical flat-leaf measurements

The earlier flat-leaf price allowed a block’s worth of explicit
8-byte curve checks to take **9.47 seconds** on the tested Apple M4.
The revised price accounts for operand width, and the explicit backend
uses fixed-capacity arithmetic. The historical study uses the old per-input
budget of 656 units plus four per serialized witness byte. The current
draft lets each input declare an absolute allowance.
[Current work accounting](../../register-script.md#work-accounting) ·
[Legacy hash extension](../../register-script-legacy-hashes.md) ·
[Replay](replay.py)

### Funding and charges

Each RegScript input carries at least 41 base bytes (164 WU) in its
outpoint, empty scriptSig length and sequence. If its serialized witness
is `W` bytes, the credit `656 + 4W = 4(164 + W)` is backed by the weight
of that input. The sum of the allowances for any subset of inputs in a
4,000,000 WU block is at most 16,000,000 work units. Spend framing, outputs
and other block contents tighten the bound. It holds with mixed input
types and counts annex padding at its actual weight.
[Existing block accounting](../../validation-dos-audit.md#where-the-register-bound-comes-from)

| Operation | Previous charge | Adopted charge |
| --- | ---: | ---: |
| Named secp256k1 signature | 51 | 200 |
| Named or initial P-521 signature | 769 | 3,000 |
| Explicit signature, width `w` bytes | `1 + (10w + 4)k²` | `max(1 + (10w + 4)k², 200 + w(50 + 4l²))` |
| Explicit curve load | `1 + ceil(descriptor bytes/8) + 4k²` | Same |
| RIPEMD-160 | `2 + R` | `2 + R + ceil(R/4)` |
| HASH160 | Existing charge | Existing charge plus 1 |

The table includes dispatch. `k = ceil(w/8)`, `l = ceil(w/4)` and `R`
counts padded 64-byte RIPEMD-160 blocks. The explicit signature charge
accounts for the number of 32-bit limbs in a product and the number of
scalar bits in the verification. The named charges alone cap a block at
80,000 secp256k1 checks or 5,333 P-521 checks before other debits.
[Curve rules](../../register-curves.md) · [Fixed-capacity arithmetic](../../interpreter/explicit_curve.c)

### Block-scale measurements

Feeding nearly 16 million units to the previous tariffs and their previous
curve backend took 4.87 s for named secp256k1, 4.78 s for named P-521 and
9.47 s for 8-byte explicit signatures on an Apple M4. Funding at four
units per witness byte needs to ship together with the new signature
tariffs.

The fixed-capacity backend removed the OpenSSL setup cost for explicit
loads. At 5 bytes the load fell from 3.08 to 0.13 µs and at 8 bytes from
3.30 to 0.11 µs. Across all 66 widths the largest observed load time per
charged unit was about 14.5 ns, leaving room under the existing charge.
An 8-byte signature check fell from 58 to 21 µs. The 32-byte check rose
from 0.18 to 0.79 ms and the 66-byte check from 1.05 to 5.30 ms. Those
wider checks drive the new explicit signature charge. The arithmetic
accepts explicit descriptors under the same residue-ring rules, including
odd composite moduli. [Proof and extraction scope](../../lean/README.md#fixed-width-curve-extraction)

The following workloads each use a 3,998,000-byte witness with a
preauthenticated leaf. They spend about 15.8 million units on repeated
instructions. The timer runs the native VM with a preallocated workspace
and reports medians of three runs. The build uses Apple Clang 16, OpenSSL
3.6.2 and libsecp256k1 0.6.0.

| Repeated operation | Calls | Calibration median | Publication replay median |
| --- | ---: | ---: | ---: |
| Named secp256k1 check | 79,163 | 1.223 s | 1.254 s |
| Initial P-521 check | 5,277 | 1.228 s | 1.219 s |
| Explicit 8-byte check | 21,748 | 0.468 s | 0.469 s |
| Explicit 32-byte check | 1,584 | 1.181 s | 1.253 s |
| Explicit 48-byte check | 523 | 1.143 s | 1.170 s |
| Explicit 66-byte check | 198 | 0.963 s | 1.053 s |
| Explicit 8-byte load | 1,319,394 | 0.156 s | 0.161 s |
| RIPEMD-160 on 520 bytes | 1,130,904 | 1.178 s | 1.171 s |
| HASH160 on 520 bytes | 1,130,904 | 0.345 s | 0.350 s |
| SHA-256 on an empty value | 7,916,364 | 0.259 s | 0.259 s |

The same Apple M4 took 1.71 s for a near-full-block deployed tapscript
RIPEMD-160 workload and 1.23 s for 80,000 libsecp256k1 verifications in
Bitcoin Core. Those are calibration workloads. GSR funds 10,000 varops
per eligible WU under its own tariff, giving a nominal ceiling of 40
billion varops. Establishing a validation envelope requires mixed and
late-reject workloads, commitment and sighash processing, and
measurements on x86 and slower ARM cores.
[Tapscript calibration](../../validation-dos-audit.md#worst-case-against-deployed-tapscript)

### Signed spends

| Signed spend | Previous weight | Current weight | Current work |
| --- | ---: | ---: | ---: |
| Named secp256k1 | 530 WU | 530 WU | 235 |
| Initial P-521 | 628 WU | 974 WU | 3,039 |
| Named P-521 | 632 WU | 974 WU | 3,040 |
| Explicit secp256k1 | 5,116 WU | 2,743 WU | 10,116 |
| Explicit Finney-384 | 17,450 WU | 7,831 WU | 30,466 |
| Explicit P-521 | 54,006 WU | 20,267 WU | 80,210 |

The default P-521 fixture grows from 250 to 596 serialized witness bytes,
including a 343-byte annex. Keeping that exact spend annex-free with a
larger global credit would require 2,039 units per input. Under the same
weight bound, that change would raise the aggregate ceiling to about
48.73 million units. The adopted schedule keeps the 656-unit credit and has the
P-521 spender fund the extra work. [Draft signed receipts](../custom-curve/README.md#signed-spends)

The flat-leaf receipts require the interpreter from the original study.
From the repository root, export that revision to replay the six signed
transactions and check the hash charges at padding boundaries. Include
`--bench` for the native block-scale workloads above.

```sh
mkdir -p build/pricing-92a27c25
git archive 92a27c25 | tar -x -C build/pricing-92a27c25
cd build/pricing-92a27c25
python3 -B studies/pricing/replay.py --bench
```

## Packed instruction baseline

[459 resident workloads](packed-baseline.csv) cover scalar arithmetic,
control, cached SIGHASH, byte operations, hashing and all six REDUCE
modes. Each preauthenticated program repeats its target 4,096 times.
The median of five batches of eight native verifications includes
directory parsing, scanning, setup, dispatch, output writes and loop
control. The workspace is reused. The harness checks the remaining
balance against Python on every spend. Register and memory cases use
hot operands. The recorded compact size includes the P2MR selector,
excludes witness framing and requires a successful decoding round trip.

The Apple ARM64 default build at 6c50c456 reached 434.8 ns/tick for
520-byte register HAMMING and 37.2 ns/tick at 35 bytes. At 520 bytes,
BREAD and BWRITE used about 0.24 ns/tick each. This spread warrants
separate calibration of reduction and copy costs. The runs shared the
machine with a Lean build. Repeat on an idle machine before pricing.

```sh
make -C interpreter bench
python3 -B studies/pricing/packed.py interpreter/build/regscript_bench
```

### AArch64 vectorized reductions

The historical [NEON replay](packed-neon.csv) uses the same 459 programs and
default compiler flags. Every raw size, compact size, dispatch count
and tick count matched the baseline. Register HAMMING at 520 bytes
fell from 434.8 to 34.4 ns/tick. Across both source types, literal
and paired operands and all modes, the largest medians were 36.9
ns/tick at 35 bytes and 52.0 ns/tick at 520 bytes. The vector path
reads full 16-byte groups, then uses the scalar loop for the tail.
These figures do not bound portable builds or cold memory traffic.
The [current release](../arithmetic/reduce.md#release-verifier) uses
the same generated C on all targets and relies on compiler vectorization.

### Packed replay and additional operations

The [repeat run](packed-repeat.csv) and [93 additional cases](packed-supplement.csv)
used the same ARM64 build settings after the Lean build finished. The
459 original programs matched the NEON run in raw bytes, compact bytes,
dispatches and ticks. All 552 cases checked native balances against
Python. Run the two groups separately from the repository root.

```sh
make -C interpreter bench
python3 -B studies/pricing/packed.py interpreter/build/regscript_bench
python3 -B studies/pricing/packed.py interpreter/build/regscript_bench --supplement
```

The additional cases cover the three word formats, CompactSize packing,
program reads, byte and bit slices, digit extraction, equality, all-zero
boolean inputs and both ends of a queue. The bytes column gives the size
of each setup value. Bit slices start at bit one and take up to 255 bits.
DIGITS reads up to 64 eight-bit fields. Queue pairs perform 4,096
insertions and 4,096 removals so occupancy stays bounded. Their times
per dispatch average both operations. All reported times include setup.

| Operation on 520-byte inputs | Source | ns/dispatch | ns/tick |
| --- | --- | ---: | ---: |
| HAMMING | Register | 35.01 | 32.785 |
| NOT on all zeros | Register | 164.46 | 2.491 |
| BREAD | Memory | 15.09 | 0.229 |
| BWRITE | Memory | 15.27 | 0.231 |
| PUSHFRONT and POPFRONT | Memory | 17.74 | 0.269 |

The largest median in the repeat run was 46.203 ns/tick for the
520-byte LINF reduction with a memory source and a broadcast byte.
The largest additional median was 13.663 ns/tick for SIZE PROGRAM.
The gap between charged copies and reductions persists with hot data.
Testing cold bank access and other CPU architectures remains necessary
before using these measurements to set a portable price.

### Stream, write and control charges

The [stream run](packed-stream.csv) and [repeat](packed-stream-repeat.csv)
add 35 workloads on an Apple M4 using the default ARM64 build. Each
program repeats the target 4,096 times. Each CALL executes a one-opcode
SIZE routine. The two runs agreed on raw and compact lengths, dispatch
counts and ticks for every case. Every timed verification checked the
balance against Python. The same median-of-five protocol applies.

| Workload | First run, ns/tick | Repeat, ns/tick |
| --- | ---: | ---: |
| READ 1 byte | 17.180 | 11.433 |
| READ 255 bytes | 9.028 | 8.969 |
| ARG 520 bytes | 0.247 | 0.253 |
| WRITE 520 bytes | 0.262 | 0.261 |
| JOIN_BITS | 16.758 | 16.394 |
| CALL and SIZE | 7.795 | 8.039 |

The one-byte READ varied most among the entries shown. The larger
reads used sequential input. The 520-byte WRITE cycled through
the default queue. Neither run measures cold random access.
LOADCOMPACT covers all four encoding widths. For stream loads, the
bytes column gives the encoded field length including any prefix for
LOADCOMPACT and the payload length for ARG. Program sizes exclude
the stream. The compact round trip is checked outside the timed loop.

```sh
make -C interpreter bench
python3 -B studies/pricing/packed.py interpreter/build/regscript_bench --stream
```

### Signed transaction replay

The [first run](signed.csv) and [repeat](signed-repeat.csv) cover all
54 signed examples on Apple M4. The C transaction verifier authenticates
each raw program and checks signatures with the native backend. Every
iteration matched the Python balance, ticks, dispatches, hash calls and
compression blocks. The two runs also agree with the browser fixture
receipts. This benchmark excludes transport decompression.

For each example, the first column of timings measures a single
verification in a fresh process after workspace creation. The warm
column measures repeated verification with the same workspace after
one untimed pass. Each number is a median of five samples. The first
pass includes lazy initialization and first touches of memory. Neither
measurement controls CPU caches or background activity.

The highest warm medians were 81.435 and 80.708 ns/tick, both for HTLC
revocation. The highest first-pass medians were 417.355 and 357.724
ns/tick. Repeated executions of a single example cannot bound the cost
of a block containing unrelated programs.

From the repository root with the WCT tree configured as for the
[program size study](../program_sizes.py), run

```sh
make -C interpreter bench
python3 -B studies/pricing/signed.py interpreter/build/regscript_bench
```

### Vector traversal, indexed hashing and batch calls

The [first run](packed-traversal.csv) and [repeat](packed-traversal-repeat.csv)
cover 69 programs on Apple M4. For each program the driver calculates
the expected ticks from the [BIP formulas](../../register-script.md#work-accounting),
including entry, directory and loop costs. It checks the Python receipt
against that calculation and the native balance against Python. All 69
programs agreed in both runs, including the dispatch counts in Python.
Each timing is the median of five samples of eight native verifications.

| Operation | Cases | Highest median ns/tick across both runs |
| --- | ---: | ---: |
| CONST | 9 | 8.654 |
| HASH | 12 | 15.562 |
| JOIN | 12 | 8.617 |
| CHAIN | 12 | 28.292 |
| PATH | 8 | 17.325 |
| BATCH | 16 | 6.783 |

The grouped HASH and JOIN cases include the pushes that replenish the
queue. Both forms use one byte per segment. CHAIN ranges from zero to
255 rounds, with up to 62 prefix segments. PATH varies the initial leaf
hash and visits up to 127 levels. The BATCH cases vary arity from zero
to 15 and initialize up to 255 cursors once at program entry. All 256
visits share those ages. The byte column counts operand bytes per call.
The 253- and 520-byte constants use unrolled programs,
so entry work includes every literal. These are whole-program rates.

```sh
python3 -B studies/pricing/packed.py interpreter/build/regscript_bench --traversal
```

### Memory per active verifier

The arena limits slot storage independently of the 520-byte value
limit. A 520,000-byte arena can hold 520,000 fixed one-byte entries,
1,000 fixed 520-byte entries, or 996 explicit variable entries of up
to 520 bytes with two-byte lengths. A long witness consumed once in
order does not need an equally large arena. Increasing the arena would
benefit programs that need random access to more live data.
[Value width and integer width](../arithmetic/README.md#which-limits-would-wider-values-change)

The following sizes use Apple Clang 16 on arm64. They count storage
requests and selected C object sizes before allocator overhead.

| In-memory verifier component | Bytes |
| --- | ---: |
| Workspace header including lengths and cursor ages | 3,080 |
| Fifteen registers | 7,800 |
| Full preallocated reserve | 520,000 |
| Additional fresh arena for a full `FILL` declaration | 520,000 |
| `Machine` and `Deques` | 352 + 1,880 |
| 255 routine descriptors and 255 return frames | 8,160 + 4,080 |
| Saved registers for `RESTORE` | 7,830 |
| Page-read schedule | 3,910 |

The first three rows total 530,880 bytes. A full `FILL` arena can
bring the live allocation requests to 1,050,880 bytes even before
control state. With no bank preallocation the corresponding total
is 530,880 bytes. The final four rows add 26,212 bytes in named
objects. The actual stack also depends on compiler layout and nested
calls. The host supplies program storage separately. A flat decoded
program can require up to 4,000,000 bytes even when its execution
respects the page schedule.
[Workspace layout](../../interpreter/internal.h) ·
[Allocation policy](../../interpreter/README.md#memory-bound)

For comparison, 1,000 Tapscript items of 520 bytes hold 520,000
bytes of payload. In an illustrative C++ representation, each
`std::vector<unsigned char>` occupied 24 bytes with libc++ on the
same target. Exactly 1,000 such descriptors and two vector headers
add 24,048 bytes before spare capacity and per-item allocator overhead.
Neither calculation gives peak node RSS. A useful comparison would
include witness parsing, program buffers, allocator peaks and backend
scratch at the same worker count for both implementations.

`FILL` costs one tick per descriptor with no per-slot charge. The
implementation can acquire fresh zero-backed pages without visiting
every slot. The OS may defer work until first touch. Calibration
should time initialization alone and initialization followed by a
read or write on every page, including concurrent workers.

### Indexed reads across the arena

The [arena run](packed-arena.csv) and [repeat](packed-arena-repeat.csv)
compare 18 workloads on Apple M4. Each verification writes all 1,000
cells, then reads 4,000 cells. Hot reads alternate between runs of
ages 0 and 128. Sequential and shuffled reads visit each cell four
times. Long-form ages keep the distribution of encoded lengths equal.
Within each width the raw byte counts, dispatches and tick charges
match across all three orders. The times include setup and scanning.

At 520 bytes per cell the working set occupies all 520,000 arena
bytes. The whole verification took 133.5–135.25 µs for hot reads,
142.125–142.375 µs in order and 153.5–154.75 µs shuffled. Shuffling
raised the measured time by about 15% over hot reads. The corresponding
shuffled rates were 0.461 and 0.464 ns/tick. These measurements include
the cost of copying values. They do not force cache eviction or measure
a first read from external storage.

```sh
python3 -B studies/pricing/packed.py interpreter/build/regscript_bench --arena
```

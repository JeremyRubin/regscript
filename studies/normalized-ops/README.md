# Four million normalized RegScript operations per block

The static work count admitted **nine batched Stwo proofs or ten
plain-call proofs** in a block. On an Apple M4, the batched program was
faster, at 5.55 ms versus 6.51 ms for the same proof. Counting the batched
program’s 70,355 implicit argument assignments helps explain why it
reserved more work even though it finished sooner.
[Timing samples](timings.json) · [Full counts](corpus.json)

This experiment counted instructions, loop visits, and hash work before
running an input. The current draft reserves work separately for each
input and counts excess reservations toward block weight.
[Current rules](../../register-script.md#work-accounting) ·
[Reproduce the earlier measurements](#reproduce)

The executed-work study compares 30 signed spends and bounds SHA-256
compressions for all base RegScript programs. It proposes an operand-based
tariff for the 4 million CU pool, including the cost of traversing a hash
prefix more than once. [Worst-case work in the base RegScript leaf](executed-work.md)

## Counting rule

The block sums the static reservations of its RegScript inputs up to
4,000,000. Physical block weight and the EC budget apply separately.
A structural pass adds one for each instruction. It adds the larger arm
of an `IF`, the visit count times the body of a `REPEAT`, and the cost
of the target of a `CALL`. For a `BATCH` it adds, for each visit and
record, one for the invocation, one per argument, and the callee cost.
Routine summaries are reused. The scanner saturates at 4,000,001 and
honors a structural success marker in main.

A `CHAIN` adds one per round, using its immediate end as an upper bound
when its starting index is dynamic. A `PATH` adds one per sibling hash
and per optional leaf hash. An interior `TAKE` adds one per shifted slot.
For an unknown age the scanner reserves the first memory region's capacity minus
one. Ordinary digest opcodes cost one dispatch. Explicit EC setup and
native Schnorr checks retain the release's EC prices. The execution
pass tracks signature-site positions for programs that need them,
including positions in skipped branches. [Static scanner](static_scan.c) ·
[Native variant](candidate.patch) · [Signature-site checks](check_candidate.py)

## Native validation

| Signed fixture | Executed ops | Reserved ops | Release ms/input | Candidate ms/input | Scan alone, µs | Inputs per group | Candidate ms/group |
|---|---:|---:|---:|---:|---:|---:|---:|
| FIPS 205, unpadded | 2,976 | 4,791 | 0.0873 | 0.0879 | 0.164 | 472 | 41.5 |
| Stateful SHRINCS | 425 | 908 | 0.0121 | 0.0123 | 0.216 | 3,062 | 37.8 |
| Finney-384, fused 16-bit | 134,930 | 135,518 | 2.466 | 2.495 | 78.7 | 29 | 72.3 |
| Stwo, batched | 381,864 | 400,588 | 5.498 | 5.545 | 187.4 | 9 | 49.9 |
| Stwo, plain calls | 355,805 | 374,529 | 6.305 | 6.511 | 327.9 | 10 | 65.1 |

Each timed group serially replays the same signed input with a reused
workspace. Group size is the smaller of the static operation capacity
and the physical transaction capacity after reserving 4,000 WU for
block overhead. The Finney and Stwo weights use their 4HALF presentations.
These are repeated input validations. A node connecting a block also
processes distinct transactions and their UTXOs.

Both native builds come from release `782c569d`, using Apple Clang 16,
`-O2` and OpenSSL 3.6.2. Each input authenticates its decoded TapLeaf
and Merkle path, executes its program, and checks its receipt. The
host supplies precomputed transaction aggregates. The candidate performs
the new static pass and the normal validation scan, then executes
with ordinary per-instruction work debits removed. It retains the EC
debits. Twelve warm batches on one user-initiated thread run all six
orderings of baseline, candidate and scan alone twice. The median paired
wall-time changes were +0.43% for FIPS, +1.99% for SHRINCS, +0.86% for
Finney, +0.63% for batched Stwo, and +3.59% for plain Stwo. Raw wall
and thread CPU samples are retained. Each verifier also rejected a
truncated proof and a changed program. [Timing driver](bench.py) ·
[Native host](bench_host.c) · [Samples](timings.json)

A second 12-batch run reversed the fixture order. The batched Stwo
candidate took 5.54 ms, with a +0.24% paired change from the release.
Plain Stwo took 6.13 ms (+1.09%), Finney 2.51 ms (+0.87%), SHRINCS
12.36 µs (+1.57%), and FIPS 88.94 µs (−0.16%). Plain Stwo had the
largest timing variation. [Reversed-order samples](timings-reversed.json)

These runs use resident decoded programs. Separately, one native 4HALF
decode into a reused buffer took **48.8 µs** for batched Stwo and
**149.0 µs** for plain calls. The decoder checked the original program
bytes. Timing a streaming VM with code refills remains open. [Decode samples](decode.json)

## Capacity and digest cost

An independent Python replay counted the executed operations on 24
fixtures. Every observed count fit its native static reservation. FIPS
used 871 dispatches plus 1,860 chain rounds and 245 path hashes. Its
static charge reserves up to 3,675 chain rounds. For
WOTS-0e the reservation is 1,463 and the observed cost is 322. Eight of
the 20 signature applications reached the operation limit before the
weight limit in the single-fixture capacity calculation. [Profiler](count.py) ·
[Corpus and capacities](corpus.json)

For Stwo, ten batched inputs execute 3,818,640 operations but reserve
4,005,880. Saving **588 reserved operations per proof** would admit the
tenth. The batched form completed each verification in 9.5–14.8%
less wall time than the plain-call form across the two runs.

The digest benchmark issued **four million calls per timed sample** to
the verifier's native digest service. Each case has five
samples after warm-up, with the case order rotated. Times are medians in
seconds. The input buffers are reused. This measures the digest service
alone and excludes dispatch, authentication and transaction processing.
[Benchmark source](digests.c) · [Raw samples](digests.csv)

| Input bytes per call | SHA-256 | SHA-1 | RIPEMD-160 |
|---:|---:|---:|---:|
| 32 | 0.087 | 0.102 | 0.468 |
| 520 | 0.675 | 0.697 | 4.276 |

On this host a 520-byte RIPEMD-160 call took roughly 6.3 times as long
as SHA-256. The earlier scanner rounded this ratio up to seven digest
units per RIPEMD-160 block. The measurements inform the proposed legacy
hash extension within `0xda`. A worst-case end-to-end validation time across programs or
machines remains unestablished.
[Legacy Cryptographic Hashes for RegScript](../../register-script-legacy-hashes.md)

## One-pass digest reservation

The native study can return two reservations in the same forward traversal
of decoded bytecode. The first is the normalized operation count above.
The second sums SHA-256 compression blocks. A message of `n` bytes
uses `ceil((n + 9) / 64)` blocks including padding. A 32-byte message
scores one and a 520-byte message scores nine. `HASH256` adds one block
for its second hash of the 32-byte intermediate digest. Each `CHAIN`
round counts its full logical preimage, including prefix bytes the
native backend can reuse. TapLeaf authentication, transaction
sighashes and EC operations are outside the digest score. The score saturates
at `UINT32_MAX`, which signals that the ceiling reached the reporting limit.

The scanner tracks the maximum byte length of each of the 15 registers.
A fixed read, constant, word operation or memory declaration often determines
the input size at a later digest. An unknown branch takes the greater cost
for each counter and merges register ceilings by taking their maxima.
For a repeat, the scanner computes two estimates alongside one another.
One starts with the incoming widths, the other allows the full 520 bytes.
The first estimate applies on every visit if each register read before a
definite write can finish the body within its incoming ceiling. Otherwise
the scanner uses the general estimate. Both multiply the selected body
cost by the encoded visit count. This checks nested loops without unrolling
them or storing their instructions. [Width analysis](digest_bounds.inc)

Each routine has a fixed-size summary. When every path performs one SHA-256
of the same set of distinct, unmodified input registers, the summary
records a 15-bit mask. For example, Stwo hashes two Merkle children in
either order. Their order changes the digest but both orders have the same
preimage length. The caller knows the children occupy two 32-byte memory region
slots, so it reserves exactly two padded blocks. Other routine shapes
use their conservative body cost. The pass visits each batch record once
and computes its callee cost from the summary. Scanner storage depends on
the memory region and routine directory limits and nesting depth. The experimental
API takes resident decoded bytes. A production verifier could fold this
calculation into its required structural scan. [Routine summaries](digest_recipe.inc)
· [Native scanner](static_scan.c)

| Signed input | Normalized reservation | Digest reservation | Observed digest units |
|---|---:|---:|---:|
| Stwo, batched | 400,588 | 16,278 | 16,278 |
| Finney-384, fused 16-bit | 135,518 | 1,660 | 1,660 |
| FIPS 205, unpadded | 4,791 | 7,929 | 4,299 |
| Stateful SHRINCS | 908 | 992 | 512 |
| WOTS-0e | 1,463 | 1,394 | 253 |

All 24 signed fixtures fit both reservations, including three Stwo encodings
with identical digest counts. Their script digests all used SHA-256. Four
additional native controls checked `HASH` and `HASH256` at the 55/56-byte
padding boundary. The reference replay counted the digest algorithm and
preimage length on each call and checked the release receipt.
For FIPS the bound is 579 other blocks plus two per round for at most
3,675 rounds. Its known checksum relation reduces this to at most 3,570
rounds, or 7,719 total blocks. [Corpus](hash-corpus.json) ·
[Replay](hash_corpus.py) · [FIPS checksum bound](../../slh-dsa-sha2-128s-script.md)

On an Apple M4, both counters together took 0.68 µs per FIPS scan,
335 µs for Finney and 264 µs for batched Stwo. The operation-only mode
of the same build took 0.31, 178 and 249 µs respectively. These are
medians of 12 warm batches in alternating order on resident program bytes.
They exclude decompression and execution. [Timing driver](time_hash_scan.py)

For a block rule the two reservations can be summed across inputs and
limited independently. For scale, a hypothetical 4,000,000-unit digest
budget admits at most 444,444 hashes of 520 bytes, or 400,000
`HASH256` operations on inputs of that size. A single weighted score
can price each arm before taking the branch maximum. Its coefficients and block ceiling still
need calibration. A fuller CPU model also needs bounds for bytes moved by
`TAKE` (age times the declared slot stride), batch argument copies and
cursor resets, and decoding or traversing skipped code for signature-site
numbering. Physical weight and the separate EC charge still apply.

## Per-input contributions to a transaction compute ceiling

This section describes the historical pooling experiment. The
[current rules](../../register-script.md#work-accounting) give each
RegScript input an independent budget. Under the experiment, each
input contributes to one transaction compute budget. A RegScript
leaf can commit an **absolute** contribution above or below the default
when the output is constructed. For the provisional one-unit-per-WU scale,
let `W_i` be the physically serialized witness bytes for input `i`,
including its item count, length prefixes and annex.
Use zero for an input with no serialized witness field.
Include each input's witness exactly once and use its transmitted size
under compression.

```text
contribution_i = declared_i if present, otherwise 164 + W_i
limit          = sum(contribution_i over all inputs)

metered work of all participating inputs in the transaction ≤ limit
sum(limit once per transaction with a participating input) ≤ 4,000,000
```

Each input contributes at least 41 stripped bytes, worth 164 WU. Thus
the defaults fit under physical block weight. Inputs pool their work in
any order. Reserve the full limit before execution, even for a participating
leaf that takes an early `SUCCESS`. Debit work before performing it.
Physical weight, compression limits and EC checks still apply.
[Weight accounting](../../register-script.md#why-these-work-prices)

**Program header.** In the header study, the first byte of the decoded
`0xda` program holds the memory region count in bits 0–6. Bit 7 indicates that
a shortest-form unsigned LEB128 contribution immediately follows.

```text
byte: region_count | (has_contribution ? 0x80 : 0)
if has_contribution: uint(contribution)
memory declarations, routine directory, main
```

Memory region counts 0 through 64 already occupy exactly one byte. With the flag
clear, every ordinary leaf keeps its exact bytes, TapLeaf and witness.
With two memory regions and a 2,000-unit contribution, the directory starts
`82 d0 0f` in place of `02`, adding two program bytes. Require
`0 ≤ contribution ≤ 4,000,000`. Explicit zero contributes zero to the
pool. The header precedes the directory and every instruction, including
an early `SUCCESS`, and consumes no instruction position.

The protocol author chooses the amount when constructing that leaf.
Protocol paths with different costs can commit different amounts in
separate leaves of the same output. The TapLeaf and existing RegScript
signature message already commit the entire decoded program. For a
compressed presentation the decoder can read the flag and amount at the
start of its forward pass. Authenticate the whole leaf before accepting
the contribution. Re-encoding that leaf preserves its explicit amount;
a sibling using the default still contributes according to its physical size.
[Program encoder and pooled reservation](program_header.py) ·
[Signature commitment](../../register-script.md#transaction-signatures)

**Upgrade invariant.** For the same serialized transaction already using
the pool, old and upgraded validators must derive the same limit. All
inputs supply their physical bytes from day one, including inputs whose
scripts do not use this meter. A newly metered input or opcode can add
nonnegative work. If only recognized inputs funded the default, a spend
using 1,100 against a 1,000-unit allowance could become valid merely
because an upgrade recognized a sibling and credited 500 more units.
Existing checks continue to apply. A transaction first entering the pool
after an upgrade adds its reservation to the block then.
The study reads explicit amounts only from this RegScript directory
and uses the physical default for all other input types. Future types
can consume that pool. Reading a new override from previously opaque
bytes could change the ceiling of a mixed transaction under the old rules.
Any future format that can set the same reservation must have framing
recognizable from the outset. Opcode assignments still need compatible
encodings; the experimental leaf rejected `SUCCESS` markers in routine definitions.
[RegScript upgrade rules](../../register-script.md#scan-for-success)

FIPS illustrates when a lower declaration helps. In this study the
8,220-byte witness gave the single-input transaction an 8,384-unit
default. Under the normalized operation tariff the scanner proved a
ceiling of 4,791.
With 5,000 compute units and enough physical weight left in a block, a
newly funded leaf with the same body and a 4,791-unit header could fit.
The current FIPS leaf commits to the default form. Its 8,052-byte
witness contributes 8,216 CU. The packing benefit depends on the final
tariff and how often compute constrains block construction.
[FIPS witness](../../slh-dsa-sha2-128s-script.md#test-vector-and-reference-implementation)
· [Normalized reservations](corpus.json)

The separate `header.so` study executes signed programs with this directory
reader and the release's existing per-input tariff. Its static scanners
accept the same header. The accounting helper separately computes the
proposed transaction reservation, including default-only siblings. These
checks cover wire format, commitments, and reservation arithmetic. All
24 original signed fixtures replayed with their original receipts. In the
signed 2,000-unit test, the raw and 4HALF witnesses were 419 and 197 bytes;
both supplied the committed 2,000 units. Changing the amount failed
authentication against the original output. This prototype implemented reservation arithmetic separately from execution.
The contemporary release rejected flagged counts. The current pre-activation
release accepts them and charges excess compute as weight per input.
[Signed header and 4HALF checks](check_program_header.py)

## Reproduce

Start from the repository root. The historical patches, signed witnesses and
expected receipts all target the earlier interpreter. Export their recorded
revision together, then run the following commands inside that checkout.
This uses the native C compiler, `pkg-config`, OpenSSL and libsecp256k1.

```sh
mkdir -p build/normalized-ops-1540d5c5
git archive 1540d5c5 | tar -x -C build/normalized-ops-1540d5c5
cd build/normalized-ops-1540d5c5
```

```sh
python3 -B studies/normalized-ops/build.py build/normalized-ops
python3 -B studies/normalized-ops/check_candidate.py build/normalized-ops
python3 -B studies/normalized-ops/corpus.py build/normalized-ops/candidate.so
python3 -B studies/normalized-ops/test_digest_reserve.py build/normalized-ops/candidate.so
python3 -B studies/normalized-ops/hash_corpus.py build/normalized-ops
python3 -B studies/normalized-ops/time_hash_scan.py build/normalized-ops/candidate.so
```

Replay the committed header study with the optional native build.

```sh
python3 -B studies/normalized-ops/build.py build/normalized-ops --with-program-header
python3 -B studies/normalized-ops/check_program_header.py build/normalized-ops
```

For Stwo, generate the release batch, plain-call and diagnostic proof
directories using the pinned input and the three replay commands in
the [release study](../declared-deque-results.md#reproduce). With its
example output paths, run the comparison below. The Finney fixture can
be rebuilt from the public test key. When available, passing
`--finney-file build/unified-deque/blocks-fused.bin` uses the previously
derived, hash-checked 16-bit fixture. Supply that option to the corpus
command as well to include the Finney row. The digest corpus accepts the
same four fixture options. The scan timer accepts `--finney-file` and
`--stwo-batch`.

Pass `--reverse` to the native benchmark to repeat with the opposite fixture order.

```sh
python3 -B studies/normalized-ops/bench.py --stwo-dir build/deque-stwo \
  --stwo-plain-dir build/deque-plain --output build/normalized-ops/timings.json
python3 -B studies/normalized-ops/corpus.py build/normalized-ops/candidate.so \
  --stwo-batch build/deque-stwo --stwo-plain-call build/deque-plain \
  --stwo-diagnostic build/deque-diagnostic
python3 -B -m studies.stark.ladder.bench_decode --batches 12 --iterations 128 \
  --fixture build/deque-stwo/program.4h build/deque-stwo/program.bin \
  --fixture build/deque-plain/program.4h build/deque-plain/program.bin
cc -O2 -std=c11 studies/normalized-ops/digests.c interpreter/openssl_hash.c \
  $(pkg-config --cflags --libs libcrypto) -o build/normalized-ops/digests
build/normalized-ops/digests
```

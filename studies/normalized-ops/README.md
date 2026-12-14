# Four million normalized RegScript operations per block

On an Apple M4, the batched Recursive Stwo verifier took **5.55 ms** under
the experimental rule and reserved **400,588 operations**. The same proof
using plain calls took **6.51 ms** and reserved **374,529**. A block
admits nine batched proofs or ten plain-call proofs. Accounting for the
70,355 implicit argument assignments in the batched program reverses the
ordering by CPU time. [Timing samples](timings.json) · [Full counts](corpus.json)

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
For an unknown age the scanner reserves the first bank's capacity minus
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
block overhead. The Finney and Stwo weights use their 4h presentations.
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

These runs use resident decoded programs. Separately, one native 4h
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
the same native digest service used by the verifier. Each case has five
samples after warm-up, with the case order rotated. Times are medians in
seconds. The input buffers are reused. This measures the digest service
alone and excludes dispatch, authentication and transaction processing.
[Benchmark source](digests.c) · [Raw samples](digests.csv)

| Input bytes per call | SHA-256 | SHA-1 | RIPEMD-160 |
|---:|---:|---:|---:|
| 32 | 0.087 | 0.102 | 0.468 |
| 520 | 0.675 | 0.697 | 4.276 |

On this host a 520-byte RIPEMD-160 call costs roughly 6.3 times as much
as SHA-256 at the same normalized count. These measurements give a CPU
calibration for the proposed unit. A worst-case end-to-end validation
time across programs or machines remains unestablished.

## Reproduce

From the repository root, build with the native interpreter's C compiler,
`pkg-config`, OpenSSL and libsecp256k1, then run the checked-in examples.

```sh
python3 -B studies/normalized-ops/build.py build/normalized-ops
python3 -B studies/normalized-ops/check_candidate.py build/normalized-ops
python3 -B studies/normalized-ops/corpus.py build/normalized-ops/candidate.so
```

For Stwo, generate the release batch, plain-call and diagnostic proof
directories using the pinned input and the three replay commands in
the [release study](../declared-deque-results.md#reproduce). With its
example output paths, run the comparison below. The Finney fixture can
be rebuilt from the public test key. When available, passing
`--finney-file build/unified-deque/blocks-fused.bin` uses the previously
derived, hash-checked 16-bit fixture. Supply that option to the corpus
command as well to include the Finney row.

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

# Worst-case work in the base RegScript leaf

The old `CHAIN` price assumed a host could reuse the SHA-256 state
after hashing a common prefix. On a 15-round chain with a 64-byte prefix
split into 62 segments, caching the prefix took **0.748 µs** on an Apple
M4. Rereading it every round took **4.143 µs** and returned the same
digest. The revised charge covers repeated prefix work so both hosts
can use the same price.
[Measured samples](sha_cost.csv) · [Hash implementations](../../interpreter/hash.c)

The current draft adopted the entry and chain charges. It gives each
input its own allowance and counts excess CU toward effective weight.
The transaction pool and separate block reservation test below belong
to the historical proposal. The current draft prices an
optional initial `PATH` hash at the same rate as a parent hash. The
historical tables charge that first hash separately at its exact price.
[Current rules](../../register-script.md#work-accounting) ·
[PATH rounding comparison](../chain-path/pricing.md#how-much-conservatism-costs)

This study covers leaf `0xda` at `c0d9ff8c`, including its own named and
explicit curve instructions. The `TAKE` timings describe that revision.
The current leaf supports indexed replacement and removal at either memory region
endpoint. Bitcoin's other script versions and sigop
limits have their own accounting. The execution bounds below assume random
access to the authenticated decoded program and a resident memory arena. They
apply across programs. Wall-clock measurements apply to the listed workloads
on one machine.

## Proposed executed charge

Use four integer **ticks** per declared compute unit (CU). One tick is one
unit in the existing work table. Keeping that precision preserves a debit
for cheap instructions. It maps today's 16 million aggregate work ceiling
onto the proposed 4 million CU block ceiling. Let `D` be decoded program
bytes, including the directory. For each executed `CHAIN`, let `r` be its
actual number of rounds, `P` the prefix byte length and `p` the expanded
prefix segment count.

```text
entry ticks        = ceil(D / 8)
additional CHAIN   = k * floor(P / 64) + ceil(k * p / 8),  k = max(r - 1, 0)
input ticks        = entry ticks + existing executed debits + sum(additional CHAIN)
transaction passes when sum(input ticks) <= 4 * transaction's reserved CU
block passes the compute check when sum(transaction reservations) <= 4,000,000 CU
```

Charge entry once for the whole decoded program, including a leaf that
returns structural `SUCCESS`. This prices the structural pass even when
execution skips most of the code. For a chain, the release already pays
for the first prefix traversal and compression. The surcharge pays for
each subsequent visit to its complete blocks and for groups of eight
segment revisits. Round the groups once per chain. A host that caches the
prefix can retain the speedup and all validators derive the same charge.
[Current execution table](../../register-script.md#work-accounting)

The default remains `164 + W` CU per input, where `W` is its physically
serialized witness size. An in-script declaration replaces that input's
contribution. Pool ticks across the transaction without rounding individual
instructions or inputs to CU. Reserve the transaction allowance before VM
execution and refuse an unaffordable debit before performing the work.
The C release only returns a receipt on success. A consensus implementation
would check the live balance, including while evaluating an input that
ultimately fails. This study scores signed receipts offline.
[Header and pooling rules](README.md#per-input-contributions-to-a-transaction-compute-ceiling)

Charge RegScript's native EC operations once in this pool. The older
normalized-op experiment gave them a separate allowance. If that design
is retained, a time projection for a block must allow for both budgets
being spent. Bitcoin sigops outside RegScript continue to use their own
rules. [Normalized counting rule](README.md#counting-rule)

## What can be maximized exactly

Count a **logical SHA-256 block** each time a full-preimage implementation
compresses 64 bytes, including padding. This covers the four explicit
script hash instructions. Transaction sighashes, authentication and curve
internals have separate costs.

| Instruction | Exact maximum logical blocks per instruction | What sets the limit |
| --- | ---: | --- |
| `HASH` | 17 | At most 1,024 input bytes |
| `HASH256` | 10 | At most 520 bytes, then one block for the 32-byte digest |
| `PATH` | 1,280 | At most 127 parent hashes and one leaf hash, each at most ten blocks |
| `CHAIN` | 4,335 | At most 255 rounds of 17 blocks. A prepared-prefix implementation needs at most 525 compressions. |

The more useful maximum for pricing is **blocks per charged tick**. Under
the current tariff, the exact marginal maximum is **816/55 ≈ 14.84**. Under
the proposed tariff it is **85/86 ≈ 0.988**. Both extrema occur in
`CHAIN`. At 16 million ticks these imply whole-block upper bounds of
**237,381,818** and **15,813,953** logical SHA-256 blocks respectively.
Entry, funding, other instructions and transaction framing can tighten the
aggregate bounds. Under the earlier *four million normalized operations*
experiment the corresponding upper bound is **68 million** because plain
`HASH` can use 17 blocks for one dispatch. [Finite enumeration](hash_bounds.py)

To derive the ratios, write `s = floor(P/64)` and let `b` be the padded
block count for the prefix tail, counter and digest. Then `0 ≤ s ≤ 15`,
`b ∈ {1,2}`, and a nonempty chain performs `L = r(s+b)` logical blocks.
For a nonempty prefix vector, dispatch, selector traversal and setup cost
at least five ticks. The current marginal ratio is at most
`r(s+b)/(5+s+r*b)`. It increases with `r` and `s`. At their maxima it
decreases with `b`. Two scalar prefix sources can attain the bound at
`r=255, s=15, b=1`, giving `4,080/275 = 816/55`.

With the proposed charge, a nonempty prefix vector costs at least
`L + 5 + ceil((r-1)p/8)`. One segment implies `L ≤ 9r`. Two or more
imply `L ≤ 17r`. In both cases the excess above `L` exceeds `L/85`.
An empty prefix vector gives exactly `r` blocks for `r+3` ticks with
ordinary register operands. At 255 rounds this yields `255/258 = 85/86`.
Zero rounds consume zero blocks. The other instructions have ratios at most
`17/18` for `HASH`, `10/13` for `HASH256` and `10/11` for `PATH`.
[Release hash charges](../../register-script.md#work-accounting)

## Other work that competes for the same budget

| Resource | Executed debit to retain | Consequence at 16 million ticks |
| --- | --- | --- |
| Dispatch and shared code | One per executed instruction and invocation, plus the callee's work. Charge actual `REPEAT` visits through their bodies. | At most 16 million dispatches. Skipped bodies consume entry scan work. |
| Interior `TAKE` | `age × ceil(slot stride / 8)`, plus dispatch and value access | At most 128 MB of shifted slot bytes, including length fields. The four-million normalized rule allowed a loose 2.088 GB at 522 bytes per slot. |
| `BATCH` | Each visit pays for cursor reset bytes, each invocation for dispatch, each argument for assignment and value bytes | At most eight reset or argument-copy bytes per corresponding tick. |
| `SIGSITE here/save` | `ceil(main bytes / 8)` per executed lookup in the earlier draft | At most 128 MB of main rescans. Entry and rescans share the same ticks. |
| Native EC | Current curve-specific load and verification charges, including a verification that returns false | A named secp256k1 check consumes at least 200 ticks, named P-521 at least 3,000. Explicit domains pay by width. |

These are separate upper bounds drawn from a shared balance. A forward
site-numbering implementation can avoid a rescan, but any repeated
traversal of skipped arms still needs coverage before replacing this
charge. `READ` consumes the witness stream once. The physical block limit
bounds that input traffic independently. [Deque implementation](../../interpreter/memory.c) ·
[Batched calls](../../register-script.md#batched-calls)

## Measurements and signed spends

The native measurements use Apple M4, Apple Clang 16 `-O2`, OpenSSL 3.6.2
and libsecp256k1 0.6.0. SHA, slot shifts and layout scans are isolated
thread-CPU measurements. Signed spend timings use the native VM's monotonic
wall clock, a reused workspace, preauthenticated leaves and precomputed
transaction digests. Each number below is a median.

| Timed operation | Size or shape | Time |
| --- | --- | ---: |
| SHA-256 digest service | 64 bytes as 1 / 8 / 64 segments | 38.8 / 58.6 / 322 ns |
| `CHAIN`, 15 rounds, 64-byte prefix | 2 segments, prepared / full-preimage | 0.467 / 0.640 µs |
| Same chain | 62 segments, prepared / full-preimage | 0.748 / 4.143 µs |
| `TAKE` storage and result write | Age 256, 520-byte stride | 1.97 µs |
| Signature-site layout walk | 115,933-byte plain Stwo main | 224 µs |
| Signed WOTS-08 spend | 2,774 proposed ticks | 57.9 µs |
| Signed named secp256k1 spend | 242 proposed ticks | 15.1 µs |
| Signed explicit secp256k1 spend | 10,147 proposed ticks | 0.781 ms |
| Signed explicit P-521 spend | 80,271 proposed ticks | 4.91 ms |

The two 62-segment chain backends both receive 165 proposed instruction
ticks for scalar vector selectors. The full-preimage path took 25.1 ns per
proposed tick versus 98.6 ns per release tick.
[SHA measurements](sha_cost.csv) ·
[Memory and layout measurements](memory_cost.json)

Across 30 signed spends, **explicit secp256k1** had the highest median
time per proposed tick, **76.99 ns**. Among the 24 spends without native
EC the highest was **WOTS-08 at 20.88 ns/tick**. At these rates a fully
spent 16-million-tick budget would take **1.23 s** and **0.334 s**
respectively. These are throughput projections with other block limits
relaxed. The longest individual spend, diagnostic Stwo, took **7.986 ms**
and paid 1,456,007 ticks. The 30-fixture timings include the release VM's
existing debits and accelerated `CHAIN`. The extra proposed debits were
calculated in the reference replay, outside the timed region.
[All 210 signed timing samples](signed-timings.json)

| Signed input | Proposed CU used alone | Default CU available |
| --- | ---: | ---: |
| FIPS 205 | 2,183 | 8,384 |
| Stateful SHRINCS | 300 | 1,091 |
| WOTS-08 | 694 | 583 |
| Finney-384 | 61,177 | 46,634 |
| Stwo, batched | 180,205 | 230,938 |
| Stwo, plain calls | 177,337 | 243,973 |

Of the 24 application fixtures, 22 fit the default on the recorded input.
WOTS-08 and Finney would need additional transaction funding or a larger
declared contribution. These are observed paths. A protocol funding a
leaf must also cover its most expensive permitted witness. The default
uses compressed witness lengths where the published fixture uses 4HALF.
[All 24 tallies](executed-work.json) · [Replay](executed_work.py)

The choice of supported backend has a measurable price. If prefix-state
reuse became a validator performance requirement, dropping the surcharge
would put FIPS at 1,496 CU and WOTS-08 at 566 CU. WOTS-08 would fit its
default. The proposed higher prices cover both paths in the current API.

## Scope of the wall-time estimate

For a fixed validator, the quantity to bound is time per charged tick
over all reachable operations and states, including the prefix of a
failing execution. If each charged step takes at most `a × ticks` and
all remaining block work takes at most `H`, a mixed block takes at most
`a × 16,000,000 + H`. Summing over a single budget gives this result
directly. The same estimate applies when the sum of individual input
allowances is bounded by effective block weight. The samples measure candidate values of `a`. Establishing an
upper bound also requires covering every operation and bounding `H`.

An absolute wall time requires a specified CPU, implementation and host
cost model. A script with little executed work can still require TapLeaf
authentication, a Merkle path of up to 128 siblings, or a large structural
scan. The compression draft caps the sum of decoded bytes at 64 MB per
block, with at most 4 MB per leaf. A streaming VM that decompresses a
frame on every backward access also needs a bound on refills. The resident
VM in this study holds the decoded program separately from its 520,000-byte
memory arena. [Compression and rereads](../../p2mr-program-compression.md#resource-limits)

For whole-block calibration, account for transaction-wide aggregates, annex
hashing and per-output `SIGHASH_SINGLE` data once, then test cold inputs,
late rejection and mixed scripts on both x86 and ARM. Physical weight
bounds input count and transaction data. Those costs cannot be inferred
from the VM tick rate alone. [Validation audit](../../validation-dos-audit.md) ·
[BIP 141 block weight](https://bips.dev/141/#block-size)

## Reproduce

Export the pinned interpreter, scripts and fixtures as shown in the
[historical checkout instructions](README.md#reproduce), and run from its
root with Python assertions enabled. The four
optional fixture paths below point to locally generated Finney and Stwo
artifacts. Omit them to replay the ordinary application corpus and the
six native EC spends. The layout benchmark accepts additional decoded
programs or generated playground fixture JSON.
[Fixture generation](README.md#reproduce)

```sh
python3 -B studies/normalized-ops/hash_bounds.py
make -C interpreter BUILD=../build/current-curve-cost bench
set -- --stwo-batch build/unified-deque/final-proof \
       --stwo-plain-call build/unified-deque/proof \
       --stwo-diagnostic build/unified-deque/diagnostic-proof \
       --finney-file build/unified-deque/blocks-fused.bin
python3 -B studies/normalized-ops/executed_work.py "$@"
python3 -B studies/normalized-ops/time_signed.py build/current-curve-cost/regscript_bench "$@"
python3 -B studies/normalized-ops/memory_cost.py \
    build/pages/wasm/signature-sites.json build/pages/wasm/signature-site-restore.json \
    build/unified-deque/proof/program.bin build/unified-deque/final-proof/program.bin
cc -O2 -std=c11 studies/normalized-ops/sha_cost.c interpreter/openssl_hash.c \
    $(pkg-config --cflags --libs libcrypto) -o build/current-curve-cost/sha_cost
build/current-curve-cost/sha_cost
```

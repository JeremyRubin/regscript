# SHA-256 midstates and the two addressed hash instructions

On the same SLH-DSA signature, replacing `CHAIN` and `PATH` with ordinary
instructions raised verification time from **79.4 to 239.2 µs** on an
Apple M4. Both programs hash the same messages. The ordinary instructions
need extra dispatches to build counters, order siblings, and run the
loops. Saving the SHA-256 state after a common prefix, called a midstate,
reduces compression work. The loop and address work still has to run.
[`CHAIN`](../register-script.md#op-chain) ·
[`PATH`](../register-script.md#op-path) · [Baseline C handlers](../interpreter/hash.c)

## Measured controls

Each cell gives program bytes and executed VM instructions. The last
column gives C interpreter time for the original and combined rewrites
in microseconds on an Apple M4. The compiler changes preserve every
SHA-256 preimage, in order, for each published signature at its original
signed digest. The fixed-digest hook makes it possible to use the same
signature for programs with different TapLeaf hashes.

| Frozen witness | Existing instructions | Expand CHAIN | Expand PATH | Expand both | Original / expanded μs |
| --- | ---: | ---: | ---: | ---: | ---: |
| SLH-DSA-SHA2-128s | 199 / 871 | 217 / 10,481 | 271 / 2,551 | 289 / 12,161 | 79.4 / 239.2 |
| Stateful SHRINCS | 224 / 180 | 242 / 1,444 | 224 / 180 | 242 / 1,444 | 11.0 / 28.8 |
| Stateless SHRINCS | 231 / 627 | 249 / 7,637 | 303 / 1,897 | 321 / 8,907 | 63.6 / 179.6 |

For SLH-DSA the WOTS program tests 15 candidate hash steps for each of
245 chains. The generic loop dispatches the test even when the starting
digit skips that step. The existing CHAIN jumps straight to the start.
Stateful SHRINCS already implements its Merkle fold using ordinary
instructions because its address format differs from PATH. Stwo uses
plain HASH for its 9,491 verifier hashes.
[Stwo opcode inventory](stark/routines/opcodes.md)

Full padded SHA-256 compression blocks were identical across all four
lowerings for each proof. They totaled 4,119 for SLH-DSA, 512 for
stateful SHRINCS and 3,253 for stateless SHRINCS. The common
`public_seed || zero_padding` block began 2,024, 250 and 1,601
messages respectively. Caching this authenticated 64-byte block once
could save 2,023, 249 and 1,600 physical compressions relative to
hashing each complete message from the IV. Actual savings against the
native CHAIN implementation are smaller because it already caches
prefix blocks within each chain. These counts concern one valid
signature per scheme. They give neither worst-case costs nor a proposed
work tariff.

## Native SHA-256 continuation

The table counts padded compression blocks for four ways to hash the
same ordered messages. The per-chain case prepares the complete address
prefix once per executed CHAIN and copies it for each round. The shared
block case absorbs each repeated 64-byte first block once per signature
and resumes SHA-256 from that context for each matching message. The
combined case uses the saved context to initialize the chain prefix as
well as individual hashes. Each continuation retains the absorbed byte
count so finalization pads the full message length. All four cases
matched Python's ordinary SHA-256 digest for every preimage, including
all 32 digest bytes before protocol truncation.

| Frozen spend | SHA-256 messages | Full blocks | Per-chain blocks | Shared blocks | Combined blocks |
| --- | ---: | ---: | ---: | ---: | ---: |
| SLH-DSA-SHA2-128s | 2,026 | 4,119 | 2,577 | 2,096 | 2,096 |
| Stateful SHRINCS | 252 | 512 | 302 | 263 | 263 |
| Stateless SHRINCS | 1,603 | 3,253 | 2,007 | 1,653 | 1,653 |
| Layered RING | 665 | 773 | 773 | 773 | 773 |
| Radix-64 WCT | 870 | 887 | 887 | 887 | 887 |

The first three spends each have exactly one repeated first block,
`public_seed || 48 zero bytes`. Sharing it saves a further 481, 39
and 354 compressions respectively after per-chain prefix reuse. WCT
and RING use shorter addresses and have no repeated first block.
Reusing a partial CHAIN prefix can still save address copying.

The following times cover the OpenSSL hash loop in microseconds of CPU
time per transcript. The benchmark includes preparing and copying the
contexts, hashing the fixed message tails and final padding. It finds
matching prefixes and records the chain boundaries before timing. This
models explicit context selection by a compiler. The inputs are
contiguous recorded messages, so the timings exclude VM dispatch,
preimage construction, segment traversal and the dependency from one
computed chain digest to the next. The full-interpreter measurements
above include those costs.

| Frozen spend | Full μs | Per-chain μs | Shared μs | Combined μs |
| --- | ---: | ---: | ---: | ---: |
| SLH-DSA-SHA2-128s | 124.3 | 93.5 | 81.6 | 81.1 |
| Stateful SHRINCS | 17.1 | 11.3 | 10.5 | 10.3 |
| Stateless SHRINCS | 100.1 | 69.8 | 61.1 | 63.9 |
| Layered RING | 27.4 | 28.1 | 28.4 | 28.3 |
| Radix-64 WCT | 36.0 | 33.1 | 36.3 | 34.2 |

## Interface choice

The original expansion and hash-only experiments established the costs
of ordinary loops and the opportunity for prefix reuse. A subsequent
full-verifier experiment executes the routine table and explicit hash
continuation together. On the same FIPS signature, the dedicated
opcodes cut native verification time by 69% relative to the compact
shared routine. RegScript retains both `CHAIN` and `PATH` for that
performance benefit. [Combined study and fresh signed spend](hash-routines.md)

The [streaming SHA-256 extension draft](../register-script-introspection.md#streaming-sha-256)
lets both `SHA256STREAM` modes consume vectors. Its executable
model checks that an unaligned split yields the same digest as a
single call and that a precomputed tag state preserves the tagged
hash. See [native extension timings](pricing/extensions.md) for the
implemented vector interface. The measurements below cover the earlier
interface with block-aligned reuse.

That interface would export a block-aligned state as eight big-endian state words and
the checked count of bytes already absorbed. An empty starting context
would denote the ordinary SHA-256 IV. An absorb instruction could
process complete 64-byte blocks into another context. Finalization
would consume an explicit tail and output width, write the standard
SHA-256 padding using the full message length, and yield the requested
digest prefix. Multiple finalizations could reuse the same context.

A script using a supplied context must bind it to its intended prefix.
Creating it in the program from committed or verified seed bytes gives
the binding needed here. A raw midstate has no such provenance by
itself. Length bounds, overflow checks and canonical context encoding
belong in an eventual specification. An arbitrary chunk update
interface would also need to retain partial-block bytes.
[Existing segmented hash rationale](sha256v.md#why-one-atomic-call)

## Reproduce

Run `python3 -B studies/hash_midstate.py` in this repository. The script
loads the exact baseline evaluator, compilers and published witness
vectors from Git commit `e93dc658776461b385918cf1ee5e535a7bd10746`.
It checks the full message transcript and ordinary VM termination for
all twelve compilations. With the C benchmark dependencies installed,
pass `--native-iterations 64` to reproduce seven rotating timed batches.
The C harness preauthenticates the leaf and supplies the recorded
transaction digest. Its timer covers script execution and structural
scanning, including the OpenSSL hash callbacks. It excludes transaction
authentication and fresh signing. The reported figures use this fixed
proof control.

Pass `--prefix-iterations 1000` to run the independent continuation
comparison. The harness builds a C helper against libcrypto using
`cc` and `pkg-config`. It reports the median of nine rotating batches
per mode, with one complete transcript per iteration. The table uses
an Apple M4 and OpenSSL 3.6.2.
[OpenSSL continuation replay](hash_midstate_bench.c)

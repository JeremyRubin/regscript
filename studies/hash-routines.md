# Can routines and a SHA-256 midstate replace CHAIN and PATH?

Sharing loops and reusing a SHA-256 prefix could replace `CHAIN` and
`PATH` on the flat leaf. On the same SLH-DSA signature, the 333-byte
replacement took **264 µs** on an Apple M4. The 199-byte program with
both opcodes took **82 µs**. A separate study compares `CHAIN` and
`PATH` with ordinary instructions on the `0xda` leaf for FIPS, compact
WOTS and Finney. [Opcode comparison](chain-path/README.md)

The experimental C interpreter verifies a complete SLH-DSA-SHA2-128s
signature with both addressed opcodes removed from the program. In the
shared-table version, a single routine performs the Merkle fold for both
the 14 height-12 FORS trees and the seven height-9 XMSS trees. The signing
test builds a depth-zero P2MR output, signs its actual TapSighash using
OpenSSL, and runs the resulting witness through the native verifier. It
checks rejection after changing the signature, the committed program, or
the transaction output. [Compiler](hash_routines.py) · [Signing and authentication](hash_routines_spend.py)

## What the alternatives execute

The production FIPS leaf already encodes just one eight-byte `CHAIN`
instruction inside two loops. It runs 245 times. The two six-byte
`PATH` instructions run 21 times and collectively fold 231 parent
nodes. Removing both therefore frees 20 bytes for their replacements.
Routines share instruction bytes between call sites, while each call
still executes the body.

The experimental `MIDSTATE` absorbs a whole number of SHA-256 blocks.
The resulting register holds eight big-endian 32-bit state words and
the big-endian 64-bit number of absorbed bytes. `FINAL` takes this
register, an output width and a vector of tail segments. It hashes those
segments, pads using the full message length, and returns the requested
digest bytes. The FIPS verifier authenticates the 64-byte seed prefix
with its existing key commitment and reuses it across 2,024 of the
2,026 hashes in the frozen spend. Each WOTS round still needs a fresh
finalization with its own address, counter and preceding 16-byte digest.
[Study opcodes and native implementation](hash_routines_native.inc)

With today's `REPEAT`, the compact chain routine visits all 15 candidate
rounds. On this signature 1,770 hashes are needed across 3,675 candidates.
An alternative checks the four bits of the starting digit, then runs groups
of 8, 4, 2 and 1 rounds. The Merkle routine reads and orders two children,
updates the parent index and height, then finalizes the hash. The compact
shared schedule runs one tree per visit, first FORS and then XMSS.

A separate experiment adds a bounded `FOR_RANGE(start,end)` to routine
bodies. It exposes the actual round ordinal, includes the start and
excludes the immediate end. It handles the zero-round case directly.
Compared with the 15-visit guarded loop, this removes 7,350 predicate
and branch dispatches on the identical signature. [Range trial and input controls](hash_routines_range.py)

## Measured cost on the same signature

Times are Apple M4 median microseconds per native verification. The
runner rotated the variants over 15 batches of 512 executions each,
using Apple Clang 16, `-O2` and OpenSSL 3.6.2. The main timing column
imports the explicit state when it is used. The last column enables a
one-entry cache of the decoded context, keyed by all 40 bytes and
cleared between verifications. A dash means that control was omitted.

| FIPS implementation | Program bytes | Body dispatches | Native µs | Cached context µs |
| --- | ---: | ---: | ---: | ---: |
| Published flat leaf, both opcodes | 199 | 871 | 82.3 | — |
| Same code in a routine table | 205 | 871 | 83.1 | — |
| Table, both opcodes, explicit midstate for the other seeded hashes | 211 | 872 | 83.2 | 82.3 |
| Keep `CHAIN`, inline the two Merkle folds | 296 | 2,541 | 109.3 | — |
| Keep `CHAIN`, share the Merkle fold | 371 | 2,873 | 114.0 | — |
| Keep `PATH`, group chain rounds in powers of two | 311 | 7,838 | 195.5 | — |
| Remove both, compact guarded loops and inline folds | 315 | 12,151 | 252.9 | 243.3 |
| Remove both, grouped rounds and shared three-level fold | 471 | 9,839 | 224.6 | 215.6 |
| Remove both, shared 21-visit schedule | 333 | 12,832 | 263.6 | 256.1 |
| Optional range loop, keep `PATH` | 221 | 3,132 | 124.6 | 120.0 |
| Optional range loop, inline both folds | 306 | 4,801 | 150.9 | 144.6 |
| Optional range loop, shared 21-visit schedule | 325 | 5,482 | 162.8 | 155.4 |

Across the 15 programs, the Python reference compared each full
preimage in order against the release verifier, using ordinary SHA-256
over the saved prefix and tail. The native build used real chaining
states, accepted the original signature, rejected mutations to its
randomizer and final Merkle sibling, and matched the predicted work
balance. The current provisional meter reports 5,884 units for the
published leaf, 26,463 for the shared 333-byte leaf and 18,861 for its
range-loop counterpart. [All counters and timing batches](hash-routines-m4.json)

The signature dominates witness size. On the same depth-one presentation
the 333-byte program changes the serialized witness from 8,222 to
8,358 bytes. With external 4HALF, the 199-byte baseline encodes to 220
bytes and the 333-byte schedule to 317, before a transport tag.
[4HALF encoder](stark/ladder/parse.py)

The release opcodes can also benefit from prefix reuse in the host.
Caching the first complete block across hashes brings the unchanged
199-byte program to 80.6 µs. Applying that same optimization to a
468-byte fully generic script using ordinary `HASH` brings it from
238.7 to 225.3 µs. This control performs the same bytecode and work
debits in each pair.

## ISA decision

RegScript retains both `CHAIN` and `PATH` for their measured performance.
On the same FIPS signature, the dedicated opcodes used 31% of the
verification time of the compact shared routine with a SHA-256 midstate
(82.3 vs 263.6 µs). Even with the experimental dynamic-start loop,
that shared routine took 162.8 µs on the tested Apple M4.

## Reproduce

The trial patches target the flat-leaf interpreter used for the
measurements. Export that revision from the repository root so the
patches, interpreter and fixtures match. Use Python, C and C++ compilers
and the native interpreter's OpenSSL and libsecp256k1 build dependencies.
Fresh signing also requires an OpenSSL CLI with SLH-DSA-SHA2-128s.

```sh
mkdir -p build/hash-routines-84a35366
git archive 84a35366 | tar -xf - -C build/hash-routines-84a35366
cd build/hash-routines-84a35366
python3 -B studies/hash_routines.py --4h
python3 -B studies/hash_routines_native.py
python3 -B studies/hash_routines_range.py
python3 -B studies/hash_routines_native.py --benchmark --iterations 512 --batches 15
python3 -B studies/hash_routines_spend.py shared_schedule
python3 -B studies/hash_routines_spend.py range_schedule
```

The fixed-workload comparison uses the published unpadded signature at
its original signing digest. This holds all digits, sibling values,
path directions and hash preimages constant across different programs.
The native timer includes structural scanning, routine calls, work
metering and real SHA-256 continuation. It excludes TapLeaf authentication
and supplies the fixed signing digest. The fresh-spend control separately
authenticates its program and derives its transaction digest. The tests
build the experimental opcodes in a temporary copy of the interpreter.

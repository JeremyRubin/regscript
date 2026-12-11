# SHA-256 midstates and the two addressed hash instructions

In the December 11 RegScript baseline, both addressed instructions can
be expressed with ordinary HASH, REPEAT, byte operations and control
flow. CHAIN also handles a witness-dependent starting digit, constructs
the big-endian round counter and feeds each truncated digest into a
fresh padded SHA-256 computation. PATH reads the sibling, orders the
children and encodes the height and shifted parent index at each level.
A SHA-256 midstate supplies the reusable prefix for these computations.
The program would still implement the addressing and loop control.
[Baseline C handlers](../interpreter/hash.c)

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

## Interface choice

Keep CHAIN and PATH for the pre-release ISA on this evidence. Test a
general SHA-256 prefix operation independently. A small initial design
would export a block-aligned state as eight big-endian state words and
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

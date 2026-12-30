# Opcode design space for exact FIPS 205 verification

Two addressed hash instructions brought the signed stack Script
verifier from **181,847 program bytes down to 625**. A batched register
prototype took 199 bytes and the current draft takes 182. All check a
standard SLH-DSA-SHA2-128s signature on the transaction digest. A
dedicated opcode could shrink the program further, but it would need
its own consensus verifier and measured work price.
[Current application BIP](../slh-dsa-sha2-128s-script.md) · [FIPS 205]

## Full Script and witness comparison

| Exact FIPS 205 design | Program on wire | Expanded Script | Serialized depth-one P2MR input witness | Evidence |
| --- | ---: | ---: | ---: | --- |
| Stack Script with both [indexed hash operations](indexed-sha256.md) | 625 B | 5,016 B | 9,340 B | Fixed signed vector, no annex |
| Also extract big-endian bit fields | 387 B | 4,135 B | 8,956 B | Fixed signed vector, no annex |
| [Batched register leaf](register-leaf-experiment.md) with 12 instruction families | 199 B | Executes directly | 8,713 B | Fixed signed vector, no annex |
| [Current RegScript verifier](../slh-dsa-sha2-128s-script.md) | 182 B | Executes directly | 8,205 B | Fixed signed vector, no annex |
| Original compiler with `OP_PUSHSIGHASH`, `OP_SHA256V`, `OP_UNPACK` | 181,847 B | 181,877 B | 191,637 B | Fixed signed vector, no annex |
| Dedicated FIPS verifier opcode | 35 B | 35 B | 7,959 B | Projected serialization; hypothetical opcode |

The 625-byte stack Script's fixed vector uses 491 sixteen-byte signature
items, 28 auxiliary items and a 33-byte control block. Its 4,381
decoded opcode positions, 539 peak stack items and 7,753 work units
fit the proposed limits. The FIPS computation makes 2,130 hash calls
and processes 4,326 SHA256 compression blocks for this signature.
The exact encoded size depends on marker escapes in the key commitment.
[Stack test vector](../demo/vectors/studies/compact_fips205_hints_spend.json)

The dedicated-opcode row uses 31 252-byte signature items, one
44-byte item, a 32-byte public-key literal, a 33-byte control block,
and 35 bytes of witness framing. It assumes that literal needs no
compression-marker escape. Its 7,959 bytes are a projected
serialization, not a current relayable Bitcoin spend. A dedicated
opcode needs a separate consensus verifier and a benchmarked work
charge; the earlier illustrative 7,856-unit debit was based on
signature length rather than measured validation time.

The original composable Script is largely literal after moving the
public seed and 48-byte SHA2 pad into checked witness constants:
`L-E=30` bytes in the fixed vector. The Compressed Tapleaf rules
require `L-E <= w` and decoded positions `O <= w`. Thus, for
**the same expanded Script**, any encoding has the lower bound
`w >= max(O, ceil(L/2)) = 103,283` bytes before witness framing.
Further byte-level compression of this program cannot approach the
7,856-byte raw signature. A shorter expanded program, a different
resource rule, or a stronger primitive would be needed for that.
A compiler emitting nested repeats measured 895 encoded bytes using
the original opcode set. Its 163,230-byte expansion still required a
162,335-byte funded witness. The [compact verifier study](compact-fips205.md)
compares ten opcode configurations on signed spends and measures two alternative
compression modes on the same program.

## Addressed hashes in the 625-byte stack Script

| FIPS operation | Raw SHA256 message | Operation | Output |
| --- | ---: | --- | ---: |
| `F` | 102 B | Indexed chain round or initial FORS path hash | 16 B |
| `H` | 118 B | Indexed path step | 16 B |
| FORS roots `T_14` | 310 B | `OP_SHA256V` over 20 items | 16 B |
| WOTS+ public key `T_35` | 646 B | `OP_SHA256V` over 41 items | 16 B |

`OP_SHA256V` hashes at most 64 existing items and 1,024 aggregate
bytes as one raw SHA256 message. Its `T_35` call fits those bounds
while every stack item remains within 520 bytes. The Script checks
fixed-width address fields and signature-item lengths before hashing.
`OP_UNPACK` extracts numeric digest bits, indices, and WOTS+ digits;
ordinary Script checks checksum arithmetic and final root equality.
The indexed operations enforce chain steps and sibling order.

## Explored and alternative design primitives

| Primitive or design | Capability | Result for exact FIPS 205 |
| --- | --- | --- |
| [`OP_SHA256V`](sha256v.md) | Raw SHA256 of bounded, ordered stack items, returning a digest prefix | Covers all FIPS SHA2-128s hash equations, including 646-byte `T_35` |
| [`OP_UNPACK`](unpack.md) | Extract bounded numeric symbols from packed bytes | Parses FORS, tree, leaf, and WOTS+ values in the stack program |
| [`OP_PUSHSIGHASH`](pushsighash.md) | Push the BIP 341/342 Script-path digest | Binds the signed message to the input and encoded leaf |
| [`OP_SHA256V_CHAINS` and `OP_SHA256V_PATH`](indexed-sha256.md) | Advance counter-addressed chains and fold indexed Merkle paths | Compute WOTS+, FORS and XMSS values in the stack program |
| [Compressed Tapleaf](compressed-tapleaf.md) | Expand committed byte-escape repeats before Script execution | Encodes the 5,016-byte expanded stack Script in 625 bytes on the fixed key |
| `OP_CAT` plus a larger element limit | Assemble raw preimages for ordinary `OP_SHA256` | Could build the 646-byte `T_35` message, but adds general concatenation and a separate limit change |
| `OP_LEFT`, `OP_RIGHT`, or `OP_SUBSTR` | Select ranges of existing byte strings | Helps parsing; alone it cannot assemble FIPS hash preimages |
| [`SHA256STREAM`](../register-script-introspection.md#streaming-sha-256) | Update or finalize a saved prefix with a vector of segments | The extension model uses a 40–103 byte register state and charges each compression block |
| [`OP_PAIRCOMMIT`](https://github.com/bitcoin/bips/blob/master/bip-0442.md) | Tagged, length-framed pair commitment | Useful for Merkle commitments; its digest differs from FIPS's raw SHA256 |
| Fixed node hash, challenge parser, or unaddressed hash-chain opcode | Fuse part of one hash-based scheme | Hard to reuse; fixed framing or absent addresses does not reproduce FIPS SHA2-128s |
| `OP_BYTEPACKVERIFY` | Compare separately supplied numeric bytes with a packed value | Can bind supplied bytes, but does not build FIPS preimages or replace changing address checks |
| Dedicated SLH-DSA-SHA2-128s verifier opcode | Verify the full FIPS signature internally | Much smaller Script and witness; adds a scheme-specific consensus verifier |

`OP_SHA256V` deliberately hashes Script-selected concatenated fields.
It is a hash-of-concatenation capability, although it does not reveal
the concatenated bytes or a SHA256 midstate. Its result does not commit
to segment boundaries: a protocol must authenticate field widths and
order. FIPS fixes those widths, so adding a tag or CompactSize framing
would change its prescribed digest.

The composable program establishes feasibility for this exact
parameter set, not an activation-ready cost schedule. The Python
model measures Script behavior; worst-case Bitcoin Core validation,
including adversarial blocks and caches, still needs benchmarking.

[FIPS 205]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf

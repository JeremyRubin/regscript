# Hash-committed program compression for P2MR

Draft consensus and relay proposal.

**Deployment disclaimer. This is a proposed extension to BIP 360. The
hash-in-leaf construction requires activation of the new leaf rules.
Funding these leaves before activation can expose funds to spends that
bypass the intended script checks. The digest-omitting variant changes
Merkle authentication and requires coordination before BIP 360
activates.**
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Opt-in commitment

A wallet opts in by choosing a new P2MR leaf version, `V_PROGRAM_HASH`.
Ordinary P2MR leaves continue to carry their script bytes. An opted-in
leaf commits to the script's execution version `v` and to the hash `H`
of its exact uncompressed bytes `P`. The spender can still supply `P`
verbatim, with zero encoding overhead inside the program item.
An ordinary leaf saves the extra commitment item for scripts that gain
little from compression.

```text
H = SHA256(P)
leaf_item = v || H
tapleaf_hash = TaggedHash("TapLeaf", V_PROGRAM_HASH || 0x21 || leaf_item)
witness = [arguments..., X, leaf_item, control_block, optional annex]
```

`0x21` encodes the 33-byte leaf item length. `X` is the supplied
program item. After annex removal, require at least three witness items
and a 33-byte leaf item. Apply the ordinary BIP 360 control-block and
Merkle-path rules to authenticate it at every depth. The authenticated
`v` must be even and distinct from `0x50` and `V_PROGRAM_HASH`.
Only the preceding arguments form the execution stack.

After authenticating the leaf item, hash `X`. If `SHA256(X) == H`,
use `X` verbatim, regardless of its first byte. On a mismatch, try the
compressed format below and stream its output into SHA256. Require the
decoded digest to equal `H` and the decoder to finish successfully
before applying the rules for `v`, including any early-success rules.
A malformed encoding or a second digest mismatch fails the input.

Initially, `v = 0xc0` selects Tapscript. For an unassigned inner
version, validation succeeds after the commitment and decoding checks,
following the P2MR upgrade convention. Script positions refer to the
decoded program.
For Tapscript signatures, the sighash extension uses the outer
`tapleaf_hash` above and the code separator position in `P`. The same
signature therefore authorizes every valid transport encoding of `P`.
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation) ·
[BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#common-signature-message-extension)

## Compressed program format

This framing applies only after the direct hash check misses.

| Field | Encoding |
| --- | --- |
| Codec | One byte `01` for framed LZ4 |
| Decoded size `D` | Four bytes, unsigned little-endian |
| Frame exponent `s` | One byte, either 14, 15 or 16 |
| Frames | Exactly `ceil(D / 2^s)` records in decoded order |

Each frame starts with a four-byte little-endian word. Bit 31 selects
a raw frame. The low 31 bits give the nonzero payload length. A raw
payload contains the frame's exact decoded bytes. A compressed payload
is one LZ4 block with fresh history and a maximum match distance of
16 KiB, further limited by the bytes already decoded in that frame.
Overlapping matches copy from bytes as they are produced. Each frame
produces exactly `2^s` bytes, except for a short final frame if needed.

A compressed block ends with a literal-only sequence. A match can start
only with at least 12 decoded bytes remaining, and must leave at least
five for final literals. The final sequence's match nibble is ignored.
Reject invalid sizes or distances, truncated records, unknown codecs,
and any trailing bytes. The total decoded size must equal `D`.
[LZ4 block format](https://github.com/lz4/lz4/blob/dev/doc/lz4_Block_format.md)

A validator can feed each frame to the digest as it decodes, using a
reusable buffer and incremental hash state. An interpreter that needs
random access can retain the decoded bytes. The resource bound below
covers one full decode per input, including inputs that fail late.

## Weight and validation cost

**Charge the encoded bytes ordinary witness weight. Bound decoding
separately.** Each physical witness byte, including the compressed
payload and its framing, counts as one weight unit under BIP 141.
The actual serialized witness determines weight. Encoding is local to
wallets, relayers and block assemblers.
[BIP 141](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

Let `W` be the actual serialized size of this input's witness, including
the item count, length prefixes and annex. As a starting consensus
parameter, require a compressed item to declare
`D <= min(4,000,000, 16 * W)` before decoding. Together with the block
weight limit, this bounds decoded output on compressed inputs to 64 MB
per block. Raw inputs already pay for every program byte. The factor
16 is a draft parameter for validation benchmarks.

The transport item supplies no execution credit. For a budget derived
from witness size, use the serialized size of the same witness with
`X` replaced by an empty item. For Tapscript this means initializing
the 50-unit-per-signature budget to 50 plus that size. This keeps the
execution budget fixed across representations and prevents compressed
bytes from funding work as though the decoded bytes appeared on wire.
[BIP 342 resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

## Deterministic relay

Relayers normalize each opted-in input to one program item while
preserving the rest of the transaction and witness. Build a framed
candidate at exponent 14 using this deterministic encoder.

1. Reset the match table for each frame. Read each four-byte word as
   little-endian and use the high 13 bits of
   `word * 2654435761 mod 2^32` as its bucket.
2. At each legal match start, examine the eight most recent earlier
   positions in that bucket, newest first. Choose the longest legal
   match with an equal four-byte word, breaking ties in favor of the
   closest position. Emit the match with the pending literals and index
   the skipped positions in order. If there is no match, index the
   current position and advance one byte. Set the final literal
   sequence's unused match nibble to zero.
3. Use a raw frame if the compressed payload is at least as long as the
   frame. Choose the complete framed candidate only if it is shorter
   than `P` and passes the decoded size bound at its own witness size.
   Otherwise choose `P` verbatim.

During the ordered decode, a relayer can feed the same decoded bytes to
the hash and to the canonical encoder in 16 KiB ranges. A larger incoming
frame supplies several ranges. If raw wins, the relayer can borrow the
original raw item, reuse the decoded bytes, or replay the bounded
forward decode once to write the outgoing item. Finish checking the
received framing and hash before using the result.

Run consensus and policy checks on the normalized transaction before
admission. Store, announce and serve it under its actual wtxid. Alternate
program encodings then converge on one relay wtxid when all other
transaction and witness fields match. Miners can try other encodings
during block assembly and revalidate the selected witness. Mining a
different wtxid can reduce compact-block reconstruction hits at peers
that hold the canonical variant.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki) ·
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

A malicious relayer can change the witness weight or supply a bad
encoding and make that variant invalid. A peer can already do the same
by editing a signature. In either case the altered witness has a
different wtxid and leaves the original transaction available for relay.
[BIP 141 transaction IDs](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#transaction-id) ·
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

## Optional change to BIP 360

**This variant requires a change to BIP 360 before activation. Once a
literal-leaf rule is active, accepting witnesses that open the root
only after decompression would expand consensus validity.**

A co-deployed variant could place `v || X` directly in the leaf item
and omit `H` from the witness. For `V_PROGRAM_HASH`, it would compute
the TapLeaf over `v || X` first and test the Merkle path. On mismatch,
it would decode under the same size bound, stream the decoded bytes
into the TapLeaf hash over `v || P`, and test the path again. The
TapLeaf includes the CompactSize length of `v || P`, known from
the header before expansion. This saves the separate digest and
requires the bounded decode to precede Merkle authentication on the
compressed path. Every accepted spend still needs to authenticate
its leaf, including depth-zero spends.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Encoding example

Use `ee` as an illustrative outer version and `c0` for Tapscript.
Let `P` be 31 `OP_NOP` bytes (`61`) followed by `OP_TRUE` (`51`).
The raw item is exactly `P`. The compressed item is
`01 20000000 0e 0b000000 1f61010007506161616151`. The block emits
one literal, a 26-byte distance-one match, and five final literals.
The framed item is the canonical relay encoding for this program.

```text
H       = 34498fb521d4d121e3c3f268dc1370336928a804a06830bb3fa54ce8dc2f9317
TapLeaf = cf3afa966d3b16617f9eae8e8aa6581afc3c41b3ecb8c72861d3abfcfcd8a840
```

At depth zero with no arguments or annex, the raw and compressed
witnesses weigh 70 and 59 WU and authenticate the same leaf. Both
scripts end with a true stack value. Changing the final literal in the
compressed payload to `52` still produces a well-formed block, but the
decoded program fails its digest check.

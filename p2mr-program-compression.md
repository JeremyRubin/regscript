# Hash-committed program compression for P2MR

Draft consensus and relay proposal. Applying the encoding rule in
BIP 360's common authentication step makes it available to every P2MR
leaf version. A separate hash-in-leaf version provides a deployment
path after BIP 360 activation.

**Deployment disclaimer. This is a proposed extension to BIP 360. The
hash-in-leaf construction requires activation of the new leaf rules.
Funding these leaves before activation can expose funds to spends that
bypass the intended script checks. The digest-omitting variant changes
Merkle authentication and requires coordination before BIP 360
activates.**
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Common encoding rule for BIP 360

**This construction requires a change to BIP 360 before activation.
Once a literal-leaf rule is active, accepting witnesses that open the
root only after decompression would expand consensus validity.**

The witness keeps the ordinary BIP 360 shape. Let `v` be the leaf
version from the control block and `X` the supplied leaf item. First
try the ordinary TapLeaf hash of `X`. If its Merkle path authenticates,
use `X` verbatim. Otherwise, apply the size bound and try the compressed
format below. Stream the decoded program `P` into the ordinary TapLeaf
hash and authenticate the same path again.

```text
tapleaf_hash = TaggedHash("TapLeaf", v || CompactSize(len(P)) || P)
witness = [arguments..., X, control_block, optional annex]
```

The compressed header provides the decoded length before hashing.
Interpret the authenticated `P` under the usual rules for `v`. This
step precedes dispatch for every leaf version, including unassigned
versions. The signature digest, control block and output commitment
are identical across encodings of the same leaf. A successful raw
opening takes precedence, and every compressed opening must authenticate
before any leaf rule can succeed, including at depth zero.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Opt-in hash leaf for separate activation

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
the item count, length prefixes and annex. Allow up to 4,000,000 decoded
bytes per program. The draft also checks `D <= 16 * W` before decoding
to limit aggregate decoded output to 64 MB per block. The factor 16 is
a provisional validation parameter. The STARK smoke test and a nearly
4 MB mainnet Tapscript fit it even when measured against their encoded
program bytes alone. [Compression measurements](studies/stark/lookback/README.md#p2mr-program-encoding)

Each leaf pays for execution under its own rules. Tapscript debits
signature operations with non-empty signatures from its `50 + W`
budget. Parsing, ordinary opcodes, and work before an `OP_SUCCESSx`
can authorize the spend draw no per-operation debit from that budget.
Unassigned versions also have no execution charges. A 4 MB per-program
cap and those execution rules can therefore admit many essentially
unmetered decompressions in one block. A block-wide budget for decoded
bytes is an alternative to the per-input ratio. It would allow any
compression ratio for a 4 MB program when sufficient block budget
remains. The ratio and the aggregate budget are ways to account for
decompression, hashing and script scanning separately from execution.
[BIP 342 resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

With the common BIP 360 rule, Tapscript retains the budget derived from
the actual witness, so a compressed item can leave fewer signature
operations funded than its raw form. Relayers can fall back to the raw
item if the compressed form fails that budget. Crediting the decoded
length would instead allow more signature operations per unit of block
weight. In the separate opt-in hash leaf, calculate execution credit
from the witness serialized with `X` replaced by an empty item. That
new leaf can use an encoding-independent budget from activation.
[BIP 342 signature-operation budget](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

## Deterministic relay

Relayers normalize each input covered by the encoding rules to one
program item while preserving the rest of the transaction and witness.
Build a framed candidate at exponent 14 using this deterministic encoder.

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
   than `P` and the input passes consensus checks at the candidate's
   own witness size, including the decoded size and execution budgets.
   Otherwise choose `P` verbatim and validate that form.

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

## Encoding example

Let `P` be 31 `OP_NOP` bytes (`61`) followed by `OP_TRUE` (`51`).
The raw item is exactly `P`. The compressed item is
`01 20000000 0e 0b000000 1f61010007506161616151`. The block emits
one literal, a 26-byte distance-one match, and five final literals.
The framed item is the canonical relay encoding for this program.

Under the common encoding rule, use the one-byte control block `c1`
for a depth-zero Tapscript leaf. Both items open the same root and the
raw and compressed witnesses weigh 36 and 25 WU with no arguments or
annex.

```text
TapLeaf = 93479595b5c48351c9bb1d9aa446c427cfb7024400e4de5aa25f3075519b1d1a
```

For the separate hash leaf, use `ee` as the illustrative outer version
and `c0` as the inner version.

```text
H       = 34498fb521d4d121e3c3f268dc1370336928a804a06830bb3fa54ce8dc2f9317
TapLeaf = cf3afa966d3b16617f9eae8e8aa6581afc3c41b3ecb8c72861d3abfcfcd8a840
```

At depth zero with no arguments or annex, the raw and compressed
witnesses weigh 70 and 59 WU and authenticate the same leaf. Both
scripts end with a true stack value. Changing the final literal in the
compressed payload to `52` still produces a well-formed block, but the
decoded program fails its digest check.

```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Hash-Committed Program Compression for P2MR
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

This proposal allows Pay-to-Merkle-Root (P2MR) spends to carry leaf
programs as raw bytes or in independently decodable LZ4 frames.
The leaf commits to the decoded program, so relayers and miners can
change its encoding without changing the signature digest. Applying
the encoding rule in BIP 360's common authentication step makes it
available to every P2MR leaf version. A separate hash-in-leaf version
provides a deployment path after BIP 360 activation.

**Deployment disclaimer. This is a proposed extension to BIP 360. The
hash-in-leaf construction requires activation of the new leaf rules.
Funding these leaves before activation can expose funds to spends that
bypass the intended script checks. The digest-omitting variant changes
Merkle authentication and requires coordination before BIP 360
activates.**
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Copyright

This document is licensed under the BSD-3-Clause license.

## Motivation

P2MR ordinarily reveals the exact bytes of the executed leaf. Large
verifier scripts can contain repeated instruction sequences that
compress well, but committing to a particular encoding would fix
those bytes when the output is created. Committing to the decoded
program lets relay converge on a standard witness encoding and lets
miners choose among encodings when constructing a block. Small or
incompressible programs can travel verbatim.

## Specification

### Encoding before leaf-version dispatch

**This construction requires a change to BIP 360 before activation.
See [Backward Compatibility](#backward-compatibility).**

The witness keeps the ordinary BIP 360 shape. Apply the BIP 360 annex
and control-block checks. Let `v` be the leaf version from the control
block and `X` the supplied leaf item.

1. Compute the ordinary TapLeaf hash of `X` using `v` and check its
   Merkle path. If the path authenticates, set `P = X`.
2. If the path fails to authenticate, apply the
   [resource limits](#resource-limits) and decode `X` using the
   [compressed program format](#compressed-program-format). Stream
   the decoded program `P` into the ordinary TapLeaf hash using `v`
   and check the same path. Fail if decoding or authentication fails.
3. Apply the leaf-version rules for `v` to the authenticated `P`.
   Pass the validated encoding form, raw or compressed, to those
   rules along with `P`.

```text
tapleaf_hash = TaggedHash("TapLeaf", v || CompactSize(len(P)) || P)
witness = [arguments..., X, control_block, optional annex]
```

The compressed header provides the decoded length before hashing.
Authentication precedes dispatch for every leaf version, including
unassigned versions and depth-zero spends. The signature digest,
control block and output commitment are identical across encodings of
the same leaf.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

### Compressed program format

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

### Fixed-memory decoding

After checking the size bound, read frame records in order and derive
each frame's decoded length from `D` and `s`. Feed raw frame bytes
directly to the hash. For a compressed frame, the C reference header's
`p2mr_lz4_decode_block` feeds the hash through a single 16 KiB history
ring. The caller reuses that ring for every frame, including 32 and
64 KiB frames. The output callback can update the hash or feed a
forward parser. The caller checks the exact frame count and the end of
the encoded item before accepting its digest.
[Standalone C decoder](p2mr-program-compression/lz4_decode.h)

A streaming Tapscript implementation can scan for `OP_SUCCESSx` during
authentication and use the scan result after the entire leaf
authenticates. If execution is required, it can replay the frames once
in order. Implementations that retain the decoded script can reuse it
for both steps. The memory bound above covers decoding scratch; the
interpreter still owns its stack and operand storage.

For a leaf with backward reads, a reader can index up to 245 frame
offsets and use one `2^s`-byte decoded frame as both the resident cache
and match history. A leaf that uses repeated refills during execution
needs work accounting for those refills. The P2MR size bound covers
one forward decode and holds independently of the reader's cache.

### Resource limits

Each physical witness byte, including the compressed payload and its
framing, counts as one weight unit under BIP 141.
[BIP 141](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

Let `W` be the actual serialized size of this input's witness, including
the item count, length prefixes and annex. Before decoding a compressed
item, require `D <= min(4,000,000, 16 * W)`. The factor 16 is provisional
and can be adjusted before this BIP is adopted based on validation
benchmarks.

Each leaf version defines its own execution rules and budget. A future
leaf version may require the program to arrive in compressed form for
execution. Tapscript retains its `50 + W` budget derived from the actual
witness.
[BIP 342 signature-operation budget](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

### Deterministic relay

On the compressed path for unconfirmed transaction relay, require
`len(X) < D` before decoding the received item. Count all of `X`,
including the codec header and frame records. The decoder checks that
the actual decoded length equals `D`.

Relayers normalize each input covered by the encoding rules to one
program item while preserving the rest of the transaction and witness.
First construct the framed candidate below. Use it only if it meets
the size rule and the spend passes consensus checks with that witness.
Otherwise try `P` verbatim. Relay requires the selected form to pass
validation, including the decoded size and execution budgets at its
own witness size.

#### Framed candidate

Split `P` into 16 KiB frames (`s = 14`). Compress each frame separately
with the algorithm below. Store a compressed frame only when its LZ4
payload is shorter than the raw frame. Write the selected frame records
in order after the codec header.

Start each frame with empty buckets. At offset `p`, let `word` be the
four-byte little-endian value at `p`. The bucket number is
`(word * 2654435761 mod 2^32) >> 19`. A bucket holds its eight most
recent offsets, newest first.

1. Start at offset zero. Where at least 12 bytes remain, try the
   offsets in the current bucket as match starts. A candidate must
   have the same four-byte word and be within 16 KiB. Extend each
   match as far as the bytes agree, leaving at least five bytes at the
   end of the frame. Choose the longest match, with the closest offset
   winning ties.
2. With a match, emit the pending literals followed by the match.
   Insert every offset covered by the match into its own bucket, in
   increasing order, then resume at the first byte after the match.
   Without a match, insert the current offset, keep the byte as a
   pending literal, and advance one byte.
3. Emit the bytes from the first pending literal to the end of the
   frame as the final literal-only sequence, using a zero match nibble.

During the ordered decode, a relayer can feed the same decoded bytes to
the hash and to the canonical encoder in 16 KiB ranges. A larger incoming
frame supplies several ranges. If raw wins, the relayer can borrow the
original raw item, reuse the decoded bytes, or replay the bounded
forward decode once to write the outgoing item. Finish checking the
received framing and hash before using the result.

Run consensus and policy checks on the normalized transaction before
admission. Store, announce and serve it under its actual wtxid.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

#### Peer policy

A node enforcing canonical encoding on a peer connection may
disconnect a peer that relays an unconfirmed transaction with a
noncanonical program item. Compare against the result of the full
selection rule above, including its raw fallback. This is optional
transaction relay policy. Block download and compact-block
reconstruction use the mined witness and the consensus encoding rules.
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

## Rationale

### Decompression and execution costs

For the compressed inputs `i` in a block, let `D_i` be each declared
decoded length and `W_i` its serialized witness size. Those witnesses
are disjoint, and each of their bytes contributes one weight unit.
[BIP 141 block weight](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

```text
sum_i D_i <= 16 * sum_i W_i <= 16 * block_weight
          <= 16 * 4,000,000 = 64,000,000 bytes
```

A forward replay for execution can decompress up to that volume again.
A 4 MB per-program cap alone can admit many decompressions in one block.
Tapscript charges signature operations with non-empty signatures,
while ordinary opcodes and parsing incur no per-operation debit.
An unassigned leaf version can also succeed without execution charges.
A block-wide decoded-byte budget could replace the per-input ratio
and permit higher compression ratios when sufficient block budget
remains.
[BIP 342 resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

The common encoding rule uses actual witness size to preserve the
Tapscript signature-operation budget on raw spends. Compression can
leave fewer signature operations funded, so canonical relay falls
back to raw when the compressed input fails that budget. Crediting
the decoded size would increase the number of signature operations
available per unit of block weight. The separate hash leaf has an
encoding-independent execution budget from activation.

### Compression measurements

The proposed relay encoder produced the following program item sizes,
including the codec header and frame records. All items round-tripped
through the decoder. Ratios here compare decoded and encoded program
bytes. Consensus uses the entire input witness as the denominator.

| Program | Decoded bytes | Encoded bytes | Expansion | Median C decode (ms) |
| --- | ---: | ---: | ---: | ---: |
| Recursive Stwo regtest leaf | 144,905 | 45,342 | 3.20× | 0.187 |
| Recursive Stwo smoke test | 882,309 | 123,677 | 7.13× | 0.555 |
| BitVM2 Disprove, mainnet Tapscript input 0 | 3,941,840 | 367,900 | 10.71× | 1.729 |
| Synthetic Tapscript, 3,999,999 `OP_NOP`s then `OP_TRUE` | 4,000,000 | 19,305 | 207.20× | 0.108 |

Measurements used the native C codec from [Verification](#verification)
on an Apple M4, built with Apple Clang 16 and `-O2` and run on one
thread. The table reports the median per-pass time across 31 batches of
64 warm passes per item. Each timed pass parses frame records, borrows
raw frame bytes, and expands compressed frames into one reusable 16 KiB
buffer. The benchmark checks the decoded bytes against the source
program before timing.

The synthetic program has zero signature operations. The regtest
leaf and mainnet Tapscript use the original bytes from the published
witnesses.
[Recursive Stwo regtest spend](https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/reports/spend.hex) ·
[BitVM2 mainnet validation](https://www.usenix.org/system/files/conference/usenixsecurity26/sec26_prepub_woll.pdf#page=17)

### Witness malleability

Alternate program encodings converge on one relay wtxid when all
other transaction and witness fields match. Miners can try other
encodings during block assembly and revalidate the selected witness.
Mining a different wtxid can reduce compact-block reconstruction hits
at peers that hold the canonical variant.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki) ·
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

A malicious relayer can change the witness weight or supply a bad
encoding and make that variant invalid. A peer can already do the same
by editing a signature. In either case the altered witness has a
different wtxid and leaves the original transaction available for relay.
[BIP 141 transaction IDs](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#transaction-id) ·
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

## Verification

Lean proves that the LZ4 match-plan encoder and block decoder round-trip
every valid plan that describes the input and fits the sequence budget.
This includes overlapping matches. The canonical match-search heuristic
has the separate obligation of finding a valid plan.
[Encoder and decoder round-trip proof](https://github.com/JeremyRubin/regscript/blob/bcef909d413d7734f40ff6cd4023e4374b49636b/lean/RegScript/LZ4Block.lean#L437)

A source-linked Lean refinement proof connects the native C decoder to
the same block model. On disjoint buffers that meet the decoder's size
requirements, every schedule of positive pull limits terminates with
the model's exact output or rejection. Composing the proofs establishes
the round trip through the native C decoder for every valid match plan.
The standalone C header implements the same block format and was
checked against that decoder by differential tests.
[Native C codec](https://github.com/JeremyRubin/regscript/blob/bcef909d413d7734f40ff6cd4023e4374b49636b/studies/stark/lookback/lz4.c) ·
[C decoder refinement](https://github.com/JeremyRubin/regscript/blob/bcef909d413d7734f40ff6cd4023e4374b49636b/lean/RegScript/CSourceLZ4Pull.lean#L662) ·
[C decoder round trip](https://github.com/JeremyRubin/regscript/blob/bcef909d413d7734f40ff6cd4023e4374b49636b/lean/RegScript/CSourceLZ4Pull.lean#L683)

## Backward Compatibility

Raw P2MR spends retain their leaf commitment and execution rules under
the common encoding rule. Once literal-leaf authentication is active,
accepting a witness that opens the committed root only after
decompression expands consensus validity. Co-deployment with BIP 360
is therefore required for the common encoding rule.

The separate hash leaf uses ordinary BIP 360 Merkle authentication.
Assigning its execution rules to an unused leaf version can be
activated as a subsequent soft fork. Wallets must wait for those rules
to activate before funding a leaf of that version. `V_PROGRAM_HASH`
has no assigned value in this draft.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Alternatives

### Byte grammar

A replacement for the framed LZ4 encoding can describe the program
as literals, pairs and references to previously completed pairs.
Each reference identifies a contiguous earlier span of the decoded
program. A verifier retaining the program can copy that span once
and use the result for authentication, scanning and execution. A
streaming verifier can retain the bounded rule table and traverse it
to hash the decoded program. The experiment applies the same raw-first
authentication and physical-witness expansion limit as this draft.

On the recursive Stwo proof, the grammar yields a 43,013-byte item
for the original wide-loop RegScript program. A separate experimental
RegScript leaf with reusable routines yields a 13,412-byte item and a
238,697-WU spend. Applying the same grammar to optimized macro GSR
yields a 24,619-byte item and a 250,067-WU spend.
[Matched Stwo spends](studies/stark/routines/README.md)

On the BitVM2 Disprove script the most compressed grammar fails the expansion
limit at the original argument size. Limiting the encoder's rule count
yields a larger, admissible item. The study identifier has no wire
assignment here. Selecting this alternative would require specifying
its relay encoder and calibrating its validation costs. Adding an
encoding after activation would expand the set of witnesses accepted
for existing commitments.
[Format, resource bounds, code and measurements](studies/stark/transport/README.md)

### Stage 4h

The Stwo study also presents the decoded program using Julian Moik's
4h format. The same encoder gives 5,866 stream bytes for declared-deque
RegScript and 15,322 for GSR with function macros on the same proof.
Two independent decoders recover the committed programs. The study
charges the physical witness size, including a one-byte experimental
selector. This draft specifies framed LZ4. Adopting 4h here would
require a wire assignment, decoder bounds and validation pricing.
[4h wire format and decoders](studies/stark/ladder/README.md) ·
[Stwo comparison](studies/declared-deque-results.md)

### Opt-in hash leaf

As an alternative to changing BIP 360 before activation, assign a new
P2MR leaf version, `V_PROGRAM_HASH`. A wallet opts in by choosing this
version.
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
[compressed program format](#compressed-program-format) and stream its
output into SHA256. Require the decoded digest to equal `H` and the
decoder to finish successfully before applying the rules for `v`,
including any early-success rules. A malformed encoding or a second
digest mismatch fails the input.

Initially, `v = 0xc0` selects Tapscript. For an unassigned inner
version, validation succeeds after the commitment and decoding checks,
following the P2MR upgrade convention. Script positions refer to the
decoded program. For a witness-derived execution budget, use the
serialized size of the witness with `X` replaced by an empty item.
For Tapscript signatures, the sighash extension uses the outer
`tapleaf_hash` above and the code separator position in `P`. The same
signature therefore authorizes every valid transport encoding of `P`.
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation) ·
[BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#common-signature-message-extension)

## Test Vectors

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

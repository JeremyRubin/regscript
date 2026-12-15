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
programs as raw bytes or as one stream in Julian Moik's stage 4h format.
The leaf commits to the decoded program, so relayers and miners can
change its encoding without changing the signature digest. Applying
the encoding rule in BIP 360's common authentication step makes it
available to every P2MR leaf version. A separate hash-in-leaf version
provides a deployment path after BIP 360 activation.

The common rule requires coordination before BIP 360 activation. A wallet
using the separate hash leaf must wait for its execution rules to activate
before funding it.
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

After direct TapLeaf authentication misses, require the entire item to have
the following form. The one-byte codec identifier precedes a single 4h stream.

```text
X = 04 || stage_4h(P)
```

The following rules define the stream. `D` is the 22-bit unsigned decoded
length in the first three bytes. The other two bits in the third byte
already belong to the stream header. Read fixed-width fields starting
at the least significant bit of each byte, with the low bit of the
field first. A canonical Huffman codeword is traversed most significant
code bit first. Apply the [resource limits](#resource-limits) to `D`
before allocating output. [Pinned 4h specification and example][4h]

1. Read a four-bit integer and add four to obtain the number of meta-code
   lengths. Read that many three-bit lengths in alphabet order
   `16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15`. Any remaining
   lengths are zero.
2. Build the canonical meta Huffman tree. For every tree in this format,
   length zero omits a symbol. Give symbols of equal length consecutive
   canonical codes in symbol order. Require the present codes to fill
   the code space exactly, including trees that the payload never uses.
3. Decode exactly 437 lengths with the meta tree. Symbols 0 through 15
   give literal code lengths. Symbol 16 repeats the preceding length
   `3 + read(2)` times and requires a preceding length. Symbols 17 and
   18 emit runs of zero lengths of `3 + read(3)` and `11 + read(7)`.
   Reject any overrun. The first 400 lengths define the literal/match
   tree and the last 37 define the distance tree.
4. Initialize the recent distances to `[1, 2, 3]`. Until exactly `D`
   bytes have been produced, read one symbol from the literal/match tree.
   Symbols 0 through 255 emit their value as one byte. For any other
   symbol, divide `symbol − 256` by 36. The remainder selects a length
   range and the quotient selects the distance mode. Read the length
   range's extra bits before reading any distance bits.
5. Mode zero reads a symbol from the distance tree followed by the
   distance range's extra bits. Insert that distance at the front of the
   recent list and discard the last entry, even when this introduces a
   duplicate. Modes one through three remove the indicated recent entry
   and move it to the front. Copy the selected number of bytes from that
   distance back in the output produced so far. Require an available
   distance and a length no greater than the remaining output. Allow
   overlap by reading each byte after its source byte has been written.
6. Require zero bits to the next byte boundary and the exact end of the
   item. Reject truncation, malformed trees, invalid distances, overruns,
   nonzero padding and trailing bytes. Even an empty output requires
   the tables and valid termination.

Each range with `b` extra bits represents its base plus `read(b)`. The
first length base is 3 and the first distance base is 1. Each subsequent
base is the previous base plus two raised to the previous extra-bit count.

```text
length extra bits:
  0 × 8, then each of 1..5 repeated four times, then 8..15 once each
distance extra bits:
  0 × 4, then each of 1..13 repeated twice, then 15..21 once each
```

### Fixed-memory decoding

The [native decoder](p2mr-program-compression/four_h.cpp) checks the
size from the first four item bytes and writes the program into one
caller-supplied buffer of exactly `D` bytes. The buffer is also the
match history. The three bounded Huffman tables, 437 code lengths, three
recent distances and bit reader require constant additional space.
A validator processes at most 437 meta symbols and at most `D` payload
symbols on a successful decode. A copy spanning its source can append
the available prefix and double the initialized region until the copy
is complete. Each of the `D` output bytes is written once.

Authenticate the whole decoded program before running it or honoring
`SUCCESS`. A validator retaining the output can scan it and execute
backward calls and loops directly. Long-distance matches can refer to
any earlier output byte. The earlier 16 KiB independent-frame decoder's
streaming memory bound does not apply to 4h. The bounded decoded code
buffer is separate from the RegScript bank arena and interpreter workspace.
[Native C API](p2mr-program-compression/four_h.h)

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

For transaction relay the size comparison includes the codec identifier
and the entire 4h stream. A peer applying the shorter-than-raw policy
rejects a compressed presentation with `len(X) >= D` before decoding,
after direct authentication has missed. The raw form adds zero bytes
to the program item and wins a tie.

#### Canonical 4h candidate

For each authenticated program, build the deterministic 4h candidate
using the reference relay encoder. The offline parser tries matches at
3-, 8-, 32- and 128-byte prefixes with search depths 48, 16, 8 and 4.
It chooses a path under current symbol prices and builds length-limited
canonical trees using binary package-merge. Starting from the fixed
exploratory prices in the reference, run up to four passes, updating
prices from the preceding parse. Select the shortest full stream, and
the earliest pass on a tie. The linked parser and writer specify search
order, tie breaking, and header run choices for reproducible relay
normalization. Consensus accepts every valid 4h presentation. [Reference
parser](studies/stark/ladder/parse.cpp) · [Passes](studies/stark/ladder/parse.py) ·
[Trees and writer](studies/stark/ladder/wire.py)

Form the normalized transaction as follows. For each compressible input,
use its tagged candidate if it is strictly shorter and its decoded program
meets the expansion limit at the resulting input witness size. Use the raw
program otherwise. Preserve all other witness items and transaction fields.
Validate the resulting **whole transaction** at its physical sizes, including
leaf-specific budgets and any pooled compute reservation. If this selection
fails, try the transaction with every such program raw. Reject it for this
relay policy if neither form passes. This rule requires at most two final
transaction checks and gives the same outcome regardless of the original
presentations. A miner can validate a different mixture under the consensus
rules. [Reference normalization](demo/p2mr_transport.py)

Store, announce and serve the accepted transaction under its actual wtxid.
The match search is wallet or relay-policy work. A block validator never
needs to run it to accept a compressed block.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

#### Peer policy

A node enforcing canonical encoding on a peer connection may
disconnect a peer that relays an unconfirmed transaction with a
noncanonical program item. Compare against the result of the transaction selection rule above, including its raw fallback. This is optional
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

A validator retaining each authenticated program can reuse its decoded
bytes throughout execution.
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
leave fewer signature operations funded, so canonical relay can fall
back to an all-raw transaction when the compact selection fails that budget. Crediting
the decoded size would increase the number of signature operations
available per unit of block weight. The separate hash leaf has an
encoding-independent execution budget from activation.

### Compression measurements

The local 4h encoder produces a **5,866-byte stream**, or a **5,867-byte
tagged program item**, for the 107,333-byte declared-deque Recursive Stwo
verifier. Its original proof and hints contribute 224,896 bytes. The same
encoder produces 15,322 stream bytes for GSR with function macros and
16,540 stream bytes for inline GSR. All three commitments cover their
respective decoded programs. On an Apple M4 the native decoded-buffer
study measured 48.8 µs for this RegScript stream and 149.0 µs for the
18,901-byte plain-call stream. These timings cover the decode into a reused
buffer. TapLeaf authentication, VM execution and wallet encoding have
separate costs. [Programs and commitments](studies/declared-deque-results.md) ·
[Decode samples](studies/normalized-ops/decode.json) · [4h corpus](studies/stark/ladder/README.md)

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

The Python 4h decoder and the independent native decoder check the
same valid and malformed streams. The tests cover Julian Moik's published
worked example, duplicate recent distances, overlapping and long-distance
matches, malformed trees, exact output size, physical-witness expansion
limits, raw-first authentication, siblings, and termination. The Stwo study
also compares the decoded programs with Moik's pinned Python decoder.
For every candidate item and physical witness size, the Lean model of
the optimized C++ decoder agrees with the independent bit-by-bit 4h
specification on rejection and on every output byte. The ABI theorem
also covers a missing input, incorrect output capacity, an empty output
and arbitrary prior contents of backed caller storage. It models the
public rule to discard partial output on failure. Clang imports the
native reader, canonical table construction, 9-bit lookup and overlapping
match-copy loop. A separate proof bounds table indexes even after a
truncated read sets the native error flag. The wire theorem gives exact
output length, both expansion limits and at most one command per output
byte. [C++ decoder correspondence](lean/RegScript/FourHNativeDecode.lean) ·
[Native index bounds](lean/RegScript/FourHNativeSymbolBounds.lean) ·
[Wire specification](lean/RegScript/FourHWire.lean) · [Transport tests](demo/test_p2mr_transport.py) ·
[4h wire tests](studies/stark/ladder/test_wire.py) ·
[Independent published decoder][decoder] · [Historical LZ4 proofs](lean/RegScript/CSourceLZ4Pull.lean)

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

An alternative to the 4h encoding can describe the program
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

### Independently framed LZ4

An earlier draft selected a 16 KiB-window LZ4 block codec with independent
frame records. It offered a small streaming history and random access from
a frame boundary. The selected 4h format improves measured script sizes
and lets the decoder retain a single bounded program for backward execution.
The historical `01` framed presentation and private `02` grammar have no
assignment in this proposal. Their bytes can still authenticate as ordinary
raw leaves. [Earlier proposal and measurements](https://github.com/JeremyRubin/regscript/blob/b6308e5f/p2mr-program-compression.md) ·
[Lookback experiment](studies/stark/lookback/README.md)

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

The published 4h stream `290080630100000000618cc974e68f18d606630f`
decodes to `767e` repeated 20 times followed by `51`. Its transported
item is 21 bytes and starts with `04`. [Original worked example][4h]

For a spendable Tapscript example, let `P` be 31 `OP_NOP` bytes (`61`)
followed by `OP_TRUE` (`51`). The raw item is exactly `P`. The canonical
compressed item is `04 200080030100000000418c23ec6f1769c1ec00`. At depth
zero with control block `c1` and no arguments or annex, the serialized
witnesses occupy 36 and 24 bytes respectively. Both open the same leaf.

```text
TapLeaf = 93479595b5c48351c9bb1d9aa446c427cfb7024400e4de5aa25f3075519b1d1a
```

For the separate hash-leaf alternative, take `ee` as the illustrative
outer version and `c0` as the inner one. Under that construction the same
raw and compressed programs give 70- and 58-byte witnesses.

```text
H       = 34498fb521d4d121e3c3f268dc1370336928a804a06830bb3fa54ce8dc2f9317
TapLeaf = cf3afa966d3b16617f9eae8e8aa6581afc3c41b3ecb8c72861d3abfcfcd8a840
```

[4h]: https://gist.github.com/jmoik/cd5afdebf111c76b868802fc37c719f4/bd9c93784f80b702fe3e52e247cece12091fdfdd
[decoder]: https://gist.githubusercontent.com/jmoik/cd5afdebf111c76b868802fc37c719f4/raw/0cbbed589f6999746f178786e2201c61d8a69dca/s4h_header.py

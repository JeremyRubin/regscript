```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: 4HALF and 4HALF-F16 Compression for P2MR Programs
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A Pay-to-Merkle-Root (P2MR) output can commit to one program and let
spenders send it raw or compressed. A relay or miner can change the
encoding without changing the signature digest. In the batched Recursive
Stwo replay, 4HALF cuts the program item from 107,297 bytes to 5,871
bytes, including the compression tag. Compressed programs through 128 KiB use
one 4HALF stream. Larger programs use **4HALF-F16**, which groups
independent 4HALF streams and literal records by 16 KiB of decoded code.
The node bounds the decoded size before authenticating the program.

Making this rule available to every P2MR leaf version requires
activating it with BIP 360. This draft also describes a separate leaf
version that could add compression in a later soft fork.
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Copyright

This document is licensed under the BSD-3-Clause license.

## Motivation

Large verifiers often repeat instruction sequences. Committing to the
decoded program lets a wallet take advantage of that repetition without
locking in the wire encoding when it funds the output. The validator
tries the raw commitment first, so small programs can stay raw. For a
compressed witness it checks both the decoded size and the leaf's work
budget. A smaller witness can leave less room for execution.
[Resource limits](#resource-limits) · [Compression measurements](#compression-measurements)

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
   Pass the authenticated form (raw, 4HALF or 4HALF-F16) to those
   rules along with `P`. Raw authentication takes precedence even
   when the first byte is a compression selector.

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

If direct authentication fails, require one of the following items.
`D` is the total **decoded** program length in bytes. Reject unknown
selectors, truncated headers and a selector outside its permitted
length range. Check the [resource limits](#resource-limits) on `D`
before allocating output or expanding any record.

| Selector | Codec | Permitted top-level `D` | Body after the selector |
| --- | --- | ---: | --- |
| `04` | [4HALF](#4half) | 0–131,072 | One 4HALF stream |
| `05` | [4HALF-F16](#4half-f16) | 131,073–4,000,000 | Three-byte length, frame table and independent payloads |

These ranges select the P2MR presentation. The codecs below specify
how to decode bytes. Neither codec specifies an execution cache.
For either form, authenticate the **entire** decoded output before
applying any leaf rule, including early success.

### 4HALF

A tagged 4HALF item is the byte `04` followed by one stream in Julian
Moik's stage 4H format. Bit positions start immediately after `04`.
The same definition applies inside a 4HALF-F16 record.
[Worked example with bit offsets](#worked-4half-stream)

#### Bits and decoded size

Number the stream bytes from zero and the bits in each byte from zero
(least significant) through seven. Advance one bit cursor through the
whole stream. `read(n)` consumes the next `n` bits, taking the first
as the low bit of an unsigned integer. `read(0)` returns zero without
advancing. Reject any read that would pass the end. Huffman codewords
use the same cursor and byte order, but their **first bit is the most
significant bit of the codeword**.

Read `D = read(22)`, the exact number of bytes this stream produces.
Inside a record this is the record output length.
For stream bytes `b[0..2]`, this is
`b[0] + 256*b[1] + 65536*(b[2] & 63)`. At top level apply the
[resource limits](#resource-limits) before allocating output. The next
field begins at stream bit 22 (bit 6 of byte 2). There is no alignment
between fields, tables, or commands.

#### Canonical Huffman tables

The stream defines three prefix codes. The maximum width `B` is 7 for
the meta table and 15 for each payload table. Width zero omits a
symbol. Given the widths indexed by numeric symbol, construct each
table as follows. Here `count[n]` is the number of symbols of width
`n`, for `1 ≤ n ≤ B`.

```text
first = 0
for n = 1 through B:
    next[n] = first
    end = first + count[n]
    reject if end > 2^n
    first = 2 * end
reject unless end == 2^B

for symbol in increasing numeric order:
    n = width[symbol]
    if n > 0:
        assign symbol the n-bit representation of next[n], including leading zeros
        next[n] += 1
```

These checks require an exactly filled code space for every table,
including an unused distance table. To decode a symbol, start with an
empty prefix and append successive stream bits until the prefix equals
an assigned codeword. For example, a three-bit codeword `110` consumes
the bits `1, 1, 0` in that order. Reject if no codeword matches.

1. Read `N = 4 + read(4)`. Read `N` three-bit widths starting at bit
   26, assigning each to the next symbol in this permutation of the
   19-symbol meta alphabet. Set the other widths to zero. Build the
   meta table by **numeric** symbol order.

   ```text
   16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15
   ```

2. Decode a single sequence of **437 widths** using the meta table.
   A symbol from 0 through 15 appends that width once. Symbol 16
   appends `3 + read(2)` copies of the previous width, which may be
   zero. Reject symbol 16 when the sequence is empty. Symbol 17
   appends `3 + read(3)` zeros and symbol 18 appends `11 + read(7)`
   zeros. Reject a run that would take the sequence past 437.
3. Split the finished sequence after its first 400 entries. Those
   entries are the widths of literal/match symbols 0 through 399. The
   remaining 37 are the widths of distance symbols 0 through 36. A run
   may cross this split, and symbol 16 at the first distance width can
   repeat the last literal/match width. Build both payload tables.

#### Literals, matches and termination

Start with empty output and three recent distances `[1, 2, 3]` in
most-recent-first order. While the output has fewer than `D` bytes,
decode one literal/match symbol `s`.

- For `0 ≤ s ≤ 255`, append the single byte `s` and retain the
  current recent list.
- For `256 ≤ s ≤ 399`, let `mode = (s − 256) div 36` and
  `slot = (s − 256) mod 36`, using integer quotient and remainder.
  Decode the match length using the length slot below. Read these
  extra bits before any distance symbol or distance extra bits.

Each slot represents its base plus `read(extra[slot])`. For lengths the
base of slot 0 is 3. For distances it is 1. In each alphabet,
`base[i+1] = base[i] + 2^extra[i]`. The full arrays of extra-bit
counts are given in increasing slot order.

```text
length extra[0..35] =
  0,0,0,0,0,0,0,0, 1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4, 5,5,5,5,
  8,9,10,11,12,13,14,15
distance extra[0..36] =
  0,0,0,0, 1,1, 2,2, 3,3, 4,4, 5,5, 6,6, 7,7, 8,8, 9,9,
  10,10, 11,11, 12,12, 13,13, 15,16,17,18,19,20,21
```

For a match, let `[a, b, c]` be the current recent list. Update it
once per match according to the mode. An explicitly coded distance
can duplicate an existing entry.

| Mode | Selected distance | New recent list |
| ---: | --- | --- |
| 0 | Decode one distance symbol `i`, then `d = base[i] + read(extra[i])` from the distance alphabet | `[d, a, b]` |
| 1 | `a` | `[a, b, c]` |
| 2 | `b` | `[b, a, c]` |
| 3 | `c` | `[c, a, b]` |

Require `1 ≤ distance ≤ len(output)` and
`length ≤ D − len(output)`. For each byte of the match, in order,
append `output[len(output) − distance]` using the output length
*at that iteration*. This permits a match to copy bytes produced
earlier in the same match.

Stop exactly at `D` output bytes. There is no end symbol. Consume zero
to seven bits to reach the next byte boundary, requiring every such bit
to be zero. Require the cursor to be at the end of the item. Any extra
byte, including `00`, fails. For `D = 0` read and validate all three
tables, then apply the padding and end checks immediately. Return the
complete output only if decoding succeeds.

#### A literal-only encoder

A simple encoder can emit any program within the size limits without
searching for matches. Give meta symbols 0, 1 and 8 widths 1, 2 and 2
respectively, with all other meta widths zero. Write `D`, set
`N = 18` by writing 14 in the four-bit field, and transmit the
18 meta widths in the permutation above. Using that table, emit width
8 exactly 256 times, width 0 exactly 144 times, width 1 twice, and
width 0 exactly 35 times. The literal code for byte `v` is then its
eight-bit binary representation. Write each such codeword most
significant bit first and finish with zero padding. For the single
program byte `41` this recipe produces the following 99-byte item.
Here `(xx × n)` means `n` consecutive copies of hex byte `xx`.

```text
04 0100800388 (00 × 4) 40 (ff × 64) (00 × 18) 05 (00 × 4) 41
```

The [relay encoder](#deterministic-relay) searches for shorter
presentations.

### 4HALF-F16

`F16` denotes independent frames of **16,384 decoded bytes**, with
a possibly shorter final frame. The upfront table gives the differences
between successive payload offsets. Each difference is the number of
bytes occupied by one payload.
All compressed payloads are complete [4HALF](#4half) items, including
their `04` selectors. Fixed-width integers here are unsigned and
little-endian.

```text
K       = ceil(D / 16384)
item    = 05 || uint24(D) || table || payload[0] || ... || payload[K-1]
table   = uint16(L[0]) || ... || uint16(L[K-1])
```

Read all 24 bits of `D`. Check the entire table before expanding any
frame. Let `offset[0] = 4 + 2 × K`, measured from the selector byte.
For each frame `i` from zero through `K − 1`, let
`N[i] = min(16384, D − 16384 × i)`. Require `1 ≤ L[i] ≤ N[i]` and
set `offset[i+1] = offset[i] + L[i]`. Require `offset[K] = len(item)`.
Reject a short read. No sentinel or terminator is present.

For each frame in order, read exactly the bytes from `offset[i]`
up to but excluding `offset[i+1]`.

* If `L[i] = N[i]`, append the bytes literally, even if they form
  a valid tagged 4HALF item.
* If `L[i] < N[i]`, require the payload to start with `04` and its
  22-bit decoded length to equal `N[i]` **before** expanding it.
  Decode the enclosed 4HALF stream with empty history, fresh tables
  and recent distances `[1, 2, 3]`.
  Apply 4HALF's padding and exact end checks at the end of this
  payload. Append the resulting `N[i]` bytes.

Reject any invalid payload. An exact multiple of 16,384 has a full
final frame. The commitment covers the concatenated program
under the ordinary TapLeaf rule. A record never invokes the raw-first
commitment check, another framed decoder or a previous frame's history.

The [expansion ratio](#resource-limits) applies once to the outer
length and the actual input witness. There is no per-record ratio.
[Worked boundary example](#worked-4half-f16-item)

### Fixed-memory decoding

The [native 4HALF decoder](p2mr-program-compression/four_h.cpp) checks the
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
any earlier output byte. The bounded decoded code buffer is separate
from the RegScript memory arena and interpreter workspace.
[Native C API](p2mr-program-compression/four_h.h)

For 4HALF-F16 the table occupies at most 245 two-byte entries
(490 bytes). A single prefix sum builds the index without reading
payloads. Keeping all boundaries, including the final end offset,
takes at most 246 four-byte entries (984 bytes). A validator can
feed the TapLeaf hash one frame at a time. After authentication a read at
offset `p` in the program needs only frame `p div 16384` and byte
`p mod 16384` within it. A range can cross a boundary. The decoder
needs no shared dictionary or saved Huffman state between records.
An index alone does not validate the payloads.

### Resource limits

Each physical witness byte, including the compressed payload and its
framing, counts as one weight unit under BIP 141.
[BIP 141](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

Let `W` be the actual serialized size of this input's witness, including
the item count, length prefixes and annex. Before decoding a compressed
item `X`, require `len(X) ≤ W ≤ 4,000,000` and
`D ≤ min(4,000,000, 16 * W)`. The factor 16 is provisional
and can be adjusted before this BIP is adopted based on validation
benchmarks.

Each leaf version defines its own execution rules and budget. A future
leaf version may require the program to arrive in compressed form for
execution. Tapscript retains its `50 + W` budget derived from the actual
witness.
[BIP 342 signature-operation budget](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

### Deterministic relay

For transaction relay the size comparison includes all selectors,
length fields and payloads. A peer applying the shorter-than-raw policy
rejects a compressed presentation with `len(X) >= D` before decoding,
after direct authentication has missed. The raw form adds zero bytes
to the program item and wins a tie.

#### Canonical 4HALF candidate

For a given byte string, build the deterministic tagged 4HALF candidate
using the reference relay encoder. The offline parser tries matches at
3-, 8-, 32- and 128-byte prefixes with search depths 48, 16, 8 and 4.
It chooses a path under current symbol prices and builds length-limited
canonical trees using binary package-merge. Starting from the fixed
exploratory prices in the reference, run up to four passes, updating
prices from the preceding parse. Select the shortest full stream, and
the earliest pass on a tie. The linked parser and writer specify search
order, tie breaking, and header run choices for reproducible relay
normalization. Consensus decoding accepts every stream satisfying the
[wire rules](#compressed-program-format). [Reference
parser](studies/stark/ladder/parse.cpp) · [Passes](studies/stark/ladder/parse.py) ·
[Trees and writer](studies/stark/ladder/wire.py)

#### Canonical 4HALF-F16 candidate

Split the decoded program at multiples of 16,384. Run the canonical
4HALF encoder independently on each part, restarting the parser and
prices for each. Use the tagged result when it is strictly shorter
than that part. Otherwise use the literal bytes, including on a tie.
Write the total decoded length, the table of chosen payload lengths
and the payloads in frame order as in [4HALF-F16](#4half-f16).

#### Selecting the transaction

For each authenticated program, choose the candidate specified by the
[top-level length ranges](#compressed-program-format).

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

A node following this relay policy should decline to relay a transaction
whose [RegScript scan](register-script.md#scan-for-success) stops at
an unassigned `SUCCESS` marker. Do this before comparing canonical
presentations. An older node can authenticate the program yet lack
the execution rules needed to reproduce an upgraded node's budget
check or choice of presentation. It should skip normalization and
peer penalties for that difference. Block validation still uses the
mined witness and the consensus rules the node understands.

A node enforcing canonical encoding on a peer connection may
disconnect a peer that relays an unconfirmed transaction with a
noncanonical program item. Compare against the result of the transaction
selection rule above, including its raw fallback. This is optional
transaction relay policy. Block download and compact-block
reconstruction use the mined witness and the consensus encoding rules.
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

## Rationale

**4HALF** names Julian Moik’s **4H** format, published as *stage 4h*.
The name reads “For Hal Finney” or “four halves.” Four halvings leave
`1/16` of the original size. Actual compression depends on the program.

**4HALF-F16** names the frame size so different leaf versions can
share a wire format while using different execution strategies.
The 128 KiB cutoff allows a reader with that much decoded storage to
keep small programs intact. Above it, independent frames trade some
compression for bounded restart work. [Register Script](register-script.md#program-transport)
uses eight logical slots to price repeated fetches. Other leaves
retain their own rules.

### Decompression and execution costs

For the compressed inputs `i` in a block, let `D_i` be each declared
decoded length and `W_i` its serialized witness size. Those witnesses
are disjoint, and each of their bytes contributes one weight unit.
[BIP 141 block weight](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

```text
sum_i D_i <= 16 * sum_i W_i <= 16 * block_weight
          <= 16 * 4,000,000 = 64,000,000 bytes
```

This bounds one complete decoding pass. A validator retaining each
authenticated program can reuse its decoded bytes throughout execution.
For 4HALF-F16, RegScript also allows one free execution load per
frame, at most another `D_i` bytes per input. Its
[reload rule](register-script.md#frame-reloads) bounds further expansions
due to execution touches for a reader retaining the eight logical
frames. Authentication, structural scans and separately priced layout
scans can make their own passes over the compressed input.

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

The [declared-memory replay](studies/stark/deque_replay.py) runs two
programs on the same Recursive Stwo proof. Item sizes include all
selectors and the frame table. Reload ticks count only the extra debit
on this execution trace.

| Program | Decoded bytes | Transport | Item bytes | Paid reloads | Reload ticks |
| --- | ---: | --- | ---: | ---: | ---: |
| Batched | 107,297 | 4HALF | 5,871 | 0 | 0 |
| Plain calls | 224,222 | 4HALF-F16 | 21,483 | 1 | 2,105 |

The earlier corpus used a 107,333-byte verifier and a 5,867-byte
tagged item. Its proof and hints contribute 224,896 bytes. The same
encoder produced 15,322 stream bytes for GSR with function macros and
16,540 stream bytes for inline GSR. Those two whole-stream measurements
are codec comparisons. Both programs exceed the P2MR cutoff and would
use 4HALF-F16 for compressed transport. On an Apple M4 the native
decoded-buffer study measured 48.8 µs for this RegScript stream and
149.0 µs for the 18,901-byte plain-call stream before framing. These
timings cover the decode into a reused buffer. TapLeaf authentication,
VM execution and wallet encoding have separate costs.
[Programs and commitments](studies/declared-deque-results.md) ·
[Decode samples](studies/normalized-ops/decode.json) · [4HALF corpus](studies/stark/ladder/README.md)

### Witness malleability

For nodes applying the same execution and relay rules, alternate
program encodings converge on one relay wtxid when all other
transaction and witness fields match. Miners can try other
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

The Python and native 4HALF decoders run the same valid and malformed streams.
The tests include Moik’s worked example, duplicate recent distances,
overlapping and long-distance copies, malformed trees, and the size and
termination limits. They also check that P2MR tries the raw program first
and verifies the sibling hashes. The Stwo study checks decoded programs
against Moik’s pinned Python decoder, one compressed record at a time
for 4HALF-F16. The [reference transport](demo/p2mr_transport.py)
checks the selector ranges and record envelope. The native decoder
and the correspondence theorem below cover the inner 4HALF codec.

For every input and serialized witness size, Lean proves that the C++
decoder model and a bit-by-bit specification either both reject or return
the same bytes. The C interface proof covers a missing input, a buffer
with the wrong capacity, an empty output, and any prior bytes in a valid
buffer. On failure the caller discards any partial result.

Lean reads the native bit reader, table construction, 9-bit lookup, and
overlapping copy loop through Clang. A separate proof checks that a read
past the end of the stream keeps table indexes in bounds. The wire proof
establishes the exact output length, both size limits, and at most one
command per output byte. [C++ decoder correspondence](lean/RegScript/FourHNativeDecode.lean) ·
[Native index bounds](lean/RegScript/FourHNativeSymbolBounds.lean) ·
[Wire specification](lean/RegScript/FourHWire.lean) · [Transport tests](demo/test_p2mr_transport.py) ·
[4HALF wire tests](studies/stark/ladder/test_wire.py) ·
[Historical LZ4 proofs](lean/RegScript/CSourceLZ4Pull.lean)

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

### Witness-supplied frame schedules

The F16 table describes byte locations. Its contents depend only on
the encoded payloads. RegScript currently derives eviction decisions
from [logical execution reads](register-script.md#frame-reloads).
An alternative would let the encoder supply an eviction schedule with
the witness. A compiler could suggest a layout and a default plan,
and a spender could specialize the plan to the branches taken for
that witness without changing the committed program.

The leaf would define the reads, capacity, charges and checks on the
supplied plan. An encoder could optimize the plan offline. Validators
would only check it. A forward-only stream would also need to retain
every source page until its last compression match. Such a plan
depends on the encoder's match choices as well as execution.

An upgrade can assign meaning to a `SUCCESS` marker. A node using the
old rules sees no execution reads and cannot reconstruct a schedule
for the new instruction. Any schedule format intended to support such
upgrades must allow that node to check bounds, decoding and commitment
without requiring execution choices to be empty or consumed on
structural success. A new outer format that old nodes reject would
need its own deployment mechanism. This draft assigns no schedule field.

### A block program tree for upgradeable compression

Consider a block whose ordinary P2MR witnesses carry literal programs.
A miner could add a separate coinbase commitment to a program tree with
two kinds of leaves. A literal leaf commits to the exact program bytes
revealed by a particular transaction input. A decoder leaf commits to a
RegScript that takes an encoded byte string and emits literal bytes.
The leaf types need distinct hash domains, and the literal leaves need
a defined order, for example by transaction and input position. Only
programs revealed in the block belong in this list. A spender need not
disclose the other branches of a P2MR output.

Suppose two peers exchange a compact presentation of that block. The
sender can transmit a decoder once and refer to it for several inputs.
A receiver that already implements the decoder VM and its input/output
convention can use a newly published decoder without a software update.
It restores the literal items in their original positions, preserves the
other witness fields, and validates the reconstructed block normally.
A peer with no decoder support can request the ordinary block from a
peer serving it. A Merkle proof authenticates a supplied leaf; obtaining
the bytes still requires a peer that can supply or reconstruct them.
An improved encoder for an existing format needs no new decoder leaf.

The choice of which witness the miner commits to decides whether this
fallback works. BIP 141 commits to the exact witness serialization via
the wtxids. If the miner commits to the literal block, both peers can
verify the same block. If the miner puts encoded items in the committed
witnesses, replacing even one of them with its literal equivalent
changes the wtxid, even when both open the same P2MR leaf. An additional
program root cannot make those two blocks interchangeable. For whole
block relay alone, the existing witness commitment already authenticates
the reconstruction. A separate tree buys something more specific, such
as a short proof that a decoder was published or a particular literal
was committed at a given position. Certifying that the literal list
matches the block would require checking that correspondence.
[BIP 141](https://bips.dev/141/#commitment-structure)

There is no need to suspend block weight for compact relay. For example,
a literal block weighing 4,100,000 WU still exceeds the 4,000,000 WU
limit even if a peer can send it in one megabyte. Accepting that literal
block would split consensus with nodes enforcing BIP 141. Conversely,
bounding only reconstructed weight leaves the incoming decoder and
encoded data without a size bound, and even a decoder that emits one byte
can consume substantial work. A compact relay protocol therefore needs
a frame size limit before buffering, a memory and instruction budget
shared across decoder calls, and an output limit enforced as bytes are
emitted. A failed compact transfer can fall back to ordinary block
relay. Making a separate payload mandatory for consensus would also
require consensus bounds on that payload and its validation cost.
[BIP 141 block weight](https://bips.dev/141/#block-size)

### Byte grammar

An alternative to the 4HALF encoding can describe the program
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
a frame boundary. 4HALF-F16 retains independent restarts with the same
inner decoder used for small programs.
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

### Worked 4HALF stream

The following 21-byte P2MR item contains Moik’s 20-byte worked example.
Offsets start at bit 0 of byte `29`, immediately after the selector.
Symbol numbers are decimal and program bytes are hexadecimal.

```text
04 290080630100000000618cc974e68f18d606630f
```

| Stream bits (inclusive) | Decoded value |
| --- | --- |
| 0–21 | `D = 41` |
| 22–25 | Field value 14, so 18 meta widths follow |
| 26–79 | Present meta symbols and codewords are 1 → `110`, 2 → `10`, 17 → `111`, 18 → `0` |
| 80–147 | The resulting literal/match codewords are 81 → `00`, 118 → `01`, 126 → `10`, 344 → `11`. The distance codewords are 0 → `0` and 1 → `1` |
| 148–151 | `01`, `10` emit literal bytes `76 7e` |
| 152–156 | `11` gives symbol 344, mode 2, length slot 16. The next three bits `1,1,0` give extra value 3. Copy 35 + 3 bytes from distance 2 |
| 157–158 | `00` emits literal byte `51` |
| 159 | One zero padding bit |

The output is `76 7e` repeated 20 times followed by `51`. Replacing
the final byte `0f` with `8f` sets the padding bit and must fail.
Appending a zero byte to the original item must also fail.

Two further tagged items exercise empty output and the recent-distance
update. Item `0400008003010000000020fcff7f1303` produces zero bytes.
Item `040a0080030100000000419aef2f32f0300583c101` produces the ASCII
string `XYYYYXYXYX`. After emitting `XY`, its first match explicitly
selects distance 1, giving recent list `[1, 1, 2]`. After two more
literals, its last match selects the third entry and copies from
distance 2.

### Worked 4HALF-F16 item

Take `P` to be 131,072 copies of byte `41` followed by byte `5a`.
The canonical 175-byte item has eight identical compressed frames
and one literal byte. Repeat each parenthesized group eight times.

```text
05 010002
(1300) × 8  0100
(04004080030100000000206dfebbfd1123ff07) × 8
5a
```

The outer length is 131,073. The nine lengths occupy 18 bytes.
Payloads start at offsets 22, 41, 60, 79, 98, 117, 136, 155 and 174.
Each 19-byte 4HALF item emits one literal and a 16,383-byte match
at distance one. The final length equals the remaining decoded size
of one byte, so `5a` is literal. The minimum input witness size for the
expansion check is 8,193 bytes. At 8,192 bytes the same item fails. This is
a transport vector, independent of leaf execution.

```text
SHA256(P)  = 5e47b6d726cd9318333b6590868e2018097aa43af3a3eba70f102b6a3a9ac482
TapLeaf c0 = f2c0d97ad970e891201098ca29ef1257a89fc010b5fd893e023cd70c42ecd462
```

Setting any length to zero, changing the first inner selector to `05`,
removing the final byte, appending any byte or changing the outer
length to 131,072 must fail on the compressed path.

### P2MR commitments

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

## Provenance

Julian Moik published the original stage 4h wire description, worked
example and Python decoder. This proposal adds the selectors, the
4HALF-F16 envelope and the physical-witness expansion limit. [Original
description and example][4h] · [Moik’s decoder][decoder]

[4h]: https://gist.github.com/jmoik/cd5afdebf111c76b868802fc37c719f4/bd9c93784f80b702fe3e52e247cece12091fdfdd
[decoder]: https://gist.githubusercontent.com/jmoik/cd5afdebf111c76b868802fc37c719f4/raw/0cbbed589f6999746f178786e2201c61d8a69dca/s4h_header.py

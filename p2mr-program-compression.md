```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Compact Zstd for P2MR Programs
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A Pay-to-Merkle-Root (P2MR) output commits to a decoded program.
Tapscript (`0xc0`) must arrive raw. For other leaf versions a spender
can supply the program raw or in a restricted Zstandard encoding
without changing its signature digest. In a Recursive Stwo replay,
the batched verifier shrank from 106,075 bytes to 5,844 bytes
including framing.

A validator can keep up to 128 KiB of decoded code. Smaller programs
fit in that buffer. For larger compressed programs a witness-supplied
schedule tells the decoder which 2 KiB slot to overwrite as each new
page arrives. The spender can choose a schedule for the path taken
by this spend.

Allowing compression for unassigned leaf versions requires activating
this rule with BIP 360. This draft also describes a separate leaf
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
2. If the path fails to authenticate and `v = 0xc0`, **fail the input**.
   Do not parse a compression header or decode any bytes for Tapscript.
3. For any other version on a raw miss, apply the
   [resource limits](#resource-limits) and decode `X` using the
   [compressed program format](#compressed-program-format). Stream
   the decoded program `P` into the ordinary TapLeaf hash using `v`
   and check the same path. Fail if decoding or authentication fails.
4. Apply the leaf-version rules for `v` to the authenticated `P`.
   Pass the authenticated form (raw or compact Zstd) and any
   schedule along with `P`. Raw authentication takes precedence even
   when the first byte is a compression selector.

```text
tapleaf_hash = TaggedHash("TapLeaf", v || CompactSize(len(P)) || P)
witness = [arguments..., X, control_block, optional annex]
```

The compressed header provides the decoded length before hashing.
Authentication precedes dispatch for every leaf version, including
unassigned versions and depth-zero spends. For an unassigned version
a raw miss still requires a well-formed encoding and a valid path for
the decoded bytes. This allows older nodes to authenticate spends
after a later soft fork assigns execution rules. The signature digest,
control block and output commitment are identical across encodings of
the same leaf.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

### Compressed program format

On a raw miss with `v ≠ 0xc0`, accept only **compact Zstd**, selector
`04`. Read the shortest Bitcoin CompactSize for `D`, the decoded byte
length. Require `1 ≤ D ≤ 4,000,000` and apply the
[resource limits](#resource-limits) **before** allocating output or
decoding any block. Empty programs have only the raw form.

```text
N = ceil(D / 2048)
T = ceil(6 * max(0, N - 64) / 8)
X = 04 || CompactSize(D) || choices[T] || payload
```

The length selects the layout. A page is a unit of decoded storage.
A block is a unit of Zstd compression. Their boundaries are independent.

| Decoded length `D` | Slot choices | Payload | Maximum match distance |
| --- | --- | --- | --- |
| 1–131,072 | None | Contents of one compressed block | Bytes already emitted |
| 131,073–4,000,000 | [P2 schedule](#p2-page-schedule) | One or more blocks with headers | Smaller of 16,384 and bytes already emitted |

There is no Zstd frame header, dictionary, checksum or additional
length field. Each item starts with fresh decoder state. Decode
exactly `D` bytes and consume the entire payload. Reject a truncated
field, disallowed value, out-of-range read or write, or any failure
below. Check all blocks and match reads even in unreachable code
and after an early-success marker. Authenticate the entire output
before applying any leaf rule.

#### Block layout

Use the block and entropy coding rules of
[RFC 8878 §§3.1.1.2–3.1.1.5](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.2)
and [§4](https://www.rfc-editor.org/rfc/rfc8878.html#section-4)
with the following restrictions and clarifications. These rules
determine validity independently of encoder choice and library version.

* **Resident.** Require `1 ≤ len(payload) ≤ D`. Decode the payload
  as a final compressed block with that many content bytes. The
  implicit little-endian three-byte header has integer value
  `(len(payload) << 3) | 5`. Use the entire decoded prefix as history.
* **Scheduled.** Read at most `1 + floor(D / 1024)` blocks. Read a
  three-byte little-endian integer `h` before each block. Its size
  `s = h >> 3` must be in `1..16384`. Type `(h >> 1) & 3` selects
  raw (0, copy `s` bytes), run-length (1, repeat the next byte `s`
  times), or compressed (2, decode `s` bytes of contents). Reject
  type 3. Each block must emit 1 through 16,384 bytes without
  exceeding the remaining output. Stop at the first `h & 1 = 1`,
  which must coincide with the end of the item. Reject a missing
  final flag.

#### Compressed blocks

A compressed block consists of its literals section and sequences
section. Retain Huffman and sequence tables and recent offsets across
blocks in one item. Each item starts with no tables and recent distances
`[1, 4, 8]`. Reuse requires a previous table of the corresponding
kind. Raw and run-length blocks preserve the state.

* **Literals.** Accept all defined size formats, including wider
  encodings of small sizes. Raw and run-length literals may have
  count zero. Run-length still consumes one value byte. A Huffman
  section must regenerate at least one literal for one stream, or
  six for four streams. For `L` literals in four streams, the first
  three each emit `ceil(L / 4)` and the fourth emits the remainder.
  A zero-length fourth output requires the one-byte stream `01`.
* **Tables.** A transmitted finite state entropy (FSE) distribution
  must have at least two nonzero frequencies and normalized total
  `2^log`, counting −1 as one. The minimum accuracy log is 5.
  The table below gives inclusive limits. Distributions end at
  the last represented symbol. Ignore unused high
  bits of the distribution's final byte. In direct Huffman weights
  ignore the unused low nibble for an odd count.
* **Huffman weights.** Decode at most 255 explicit weights. For FSE
  weights initialize both states in full. Alternate states, emitting
  the current symbol before each transition. At the first transition
  requiring more bits than remain, emit the other state's current
  symbol and stop, discarding the insufficient bits. For positive
  explicit weights `w`, sum `2^(w-1)`. Require a positive sum below
  2,048. The gap to the next strictly larger power of two must itself
  be a power of two, giving the omitted last weight. Including this
  weight, require a positive even number of weights equal to one.
* **Sequences.** A zero count is exactly `00` and ends the block.
  Allow the two-byte count form for small positive counts. Require
  the reserved mode bits to be zero when present. Each sequence
  consumes its stated number of literals, then copies at least three
  bytes. Emit any remaining literals at the end. Require all indicated
  counts and lengths to fit. No FSE state update follows the last
  sequence.
* **Bitstreams.** Each backward stream must have a nonzero last byte.
  Its highest set bit is the end marker. Consume all bits below it
  and in preceding bytes exactly, except for the final FSE weight
  transition described above. No reads may borrow bits from a
  neighboring stream.
* **Distances.** Reject an offset code above 17 when used. Resolve
  repeated offsets with the zero-literal rules of
  [RFC 8878 §3.1.1.5](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.5).
  Require a positive distance within the limit above, including for
  a repeated distance minus one. A scheduled distance of **exactly
  16,384** is allowed. This inclusive bound overrides the strict
  comparison in [§3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.4).
  Copy bytes in increasing destination order, allowing overlap.

| FSE table | Symbols | Maximum accuracy log |
| --- | --- | ---: |
| Literal lengths | 0–35 | 9 |
| Offsets | 0–31 | 8 |
| Match lengths | 0–52 | 9 |
| Huffman weights | 0–11 | 6 |

### P2 page schedule

For `D > 131072`, partition the decoded program into consecutive
2,048-byte pages numbered from zero. Define `page(x) = floor(x / 2048)`.
The final page may be short. All compressed items must satisfy the
match rules below. A leaf may also require the same schedule to support
[execution reads](register-script.md#execution-page-reads).

#### Slot choices

Use 64 slots numbered 0 through 63. Page `i < 64` occupies slot `i`.
For each subsequent page in order, read one six-bit unsigned slot
number from `choices`, low bit first. Any unused high bits of the last
schedule byte must be zero.
Reject truncation. For example, choices 1, 2, 3, 4 pack as `81 30 10`.

Assign the slot **before** emitting the first byte of the new page.
This overwrites the previous occupant in full. The same slot may be
chosen again immediately. Pages at different offsets remain distinct
even if all their bytes agree. Define `end[p]` as the last page at
which page `p` is available, inclusive. The following pass computes it.

```text
for p in 0 .. N-1: end[p] = N-1
for s in 0 .. 63:  resident[s] = s
for i in 64 .. N-1:
    s = next_six_bits(choices)
    end[resident[s]] = i-1
    resident[s] = i
```

#### Match reads

For each Zstd match at distance `d`, apply the following check to
**every** destination byte offset `x` in increasing order, including
bytes copied from earlier in the same match.

```text
require end[page(x-d)] >= page(x)
```

An unavailable source fails the input even if the implementation has
all decoded bytes. A decoder can check just the final destination for
each source page within the match because destination offsets only
increase. Check all matches, including those in unreachable code and
after a leaf's early-success marker. Authenticate the resulting `D`
bytes as one program. [Worked boundary example](#scheduled-item)

### Fixed-memory decoding

The [reference decoder](p2mr-program-compression/z16.c) reads the
compact body directly. It requires the encoded bytes to remain
available and uses caller-supplied output storage and a fixed workspace.
It reads the literal streams on demand and executes sequences as it
decodes them. On the measured build the tables occupy 9,216 bytes.
A resident program uses its own output buffer for history.

For P2, match sources and destinations share 64 × 2,048 = 131,072
bytes. A decoder can look up each page's slot in the packed schedule
and check its current owner. At 4,000,000 bytes there are 1,953 full
pages and one 256-byte tail. The 1,890 explicit choices occupy 1,418
bytes on the wire. Computing `end` instead takes at most 1,954 two-byte
entries (3,908 bytes) and 64 two-byte current page numbers.

Completed pages can feed the TapLeaf hash as they arrive. Discard
all tentative results on any failure. A validator retaining the entire
program must enforce the same logical slot checks. Physical caching
is a local choice. The decoder's storage is separate from the
RegScript memory arena and interpreter workspace.
[Native C API](p2mr-program-compression/z16.h) ·
[Memory measurements](studies/stark/zstd16/README.md#where-the-memory-went)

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

#### Reference relay candidate

For reproducible relay selection, encode the entire nonempty program
in one call using [libzstd 1.5.7](https://github.com/facebook/zstd/tree/v1.5.7)
at level 20 with known source size, one thread, no dictionary and no
checksum. Set `windowLog` to 17 through 131,072 bytes and 14 above
that. Leave other parameters at their defaults. Remove the frame
header. For a resident program require exactly one final compressed
block and remove its three-byte header too. If the result cannot be
represented by this profile, there is no compressed candidate.
Check that the final candidate decodes to the original program.

This profile specifies relay output. An implementation can use any
encoder that produces byte-identical candidates. Different library
versions or builds can produce different valid streams. A decoder alone
cannot establish which stream this policy would select. Updating the
profile requires coordination between peers that expect identical
normalization. Consensus accepts any stream satisfying the
[compressed program format](#compressed-program-format).
[Reference encoder](demo/compact_zstd.py)

Finding that stream can take substantially more work than checking it.
Limit time spent encoding unconfirmed transactions and avoid repeating
the search for variants of the same decoded program. Reuse a match
parse only for the same encoder profile and decoded bytes. The actual
execution path still determines which pages must survive.

The [standalone encoder](demo/basic_zstd.py) illustrates how to
construct valid items without a Zstd library. It uses raw or run-length
literals, predefined sequence tables and explicit distances. For
scheduled programs it starts a new block every 2 KiB, so every match
source is on the destination page. Only execution reads can extend
a page's lifetime. This costs compression across page boundaries.
The caller must still check the actual witness size, execution
schedule, input allowance and effective weight. [Worked example](demo/README.md#standalone-compact-zstd-encoder)

#### Scheduled placement

For a scheduled program the encoder can decode provisionally with
slot `i mod 64` for page `i`. A 16 KiB match distance reaches back at
most eight pages, so this pass retains every possible match source.
This pass collects compression reads only. Execution may need much
older pages.

Build `last[p]`, the last decoder page that requires page `p`, starting
with `last[p] = p`. For every match destination `x` at distance `d`,
raise `last[page(x-d)]` to at least `page(x)`. Also include the
[execution reads](register-script.md#execution-page-reads) of this
spend for the RegScript leaf. Record those reads during validation of
the supplied spend. Use only the canonical stream for match lifetimes,
regardless of how the program arrived.

Fill slots 0 through 63 in order. For each later page `i`, choose
the lowest numbered slot whose occupant `p` has `last[p] < i`.
Record the choice and replace that occupant. If no such slot exists,
there is no canonical compressed candidate for this input. Otherwise
pack the choices as in [slot choices](#slot-choices). Consensus checks the
supplied choices directly and accepts any schedule satisfying the
read rules. [Reference planner and checker](demo/page_schedule.py)

#### Selecting the transaction

Leave each Tapscript item untouched. For each compressible input,
use its tagged candidate if it exists, is strictly shorter and meets
the expansion limit at the resulting input witness size. Use the raw
program otherwise. Preserve all other witness items and transaction fields.

Validate the resulting **whole transaction**. Recompute each changed
input's serialized witness size `W`, including any change to length
prefixes. Each RegScript input has its own
[allowance](register-script.md#work-accounting) of `164 + W` CU unless
its program declares an absolute `BUDGET`. A smaller witness can leave
too few ticks for that input. No other input can cover the shortfall.
Add `max(0, allowance − 164 − W)` for each RegScript input to physical
transaction weight. Recheck fee rate and limits using effective weight.

If this selection fails, try the transaction with every such program
raw. Reject it for this relay policy if neither form passes. This
requires at most two final transaction checks. A miner can validate a
different mixture and must check the resulting effective block weight.
[Reference normalization](demo/p2mr_transport.py)

Store, announce and serve the accepted transaction under its actual wtxid.
The match search is wallet or relay-policy work. A block validator never
needs to run it to accept a compressed block.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

#### Peer policy

A node following this relay policy should keep spends of unassigned
leaf versions out of its mempool. An upgraded node can admit such
spends after checking the assigned rules. Likewise, decline to relay
a transaction whose [RegScript scan](register-script.md#scan-for-success) stops at
any `SUCCESS` marker, including a call to the same or a later routine
body. Do this before comparing canonical presentations.
An older node can authenticate the program yet lack
the execution rules needed to reproduce an upgraded node's budget
check or page choices. The upgraded node can now need pages that
the old node would have overwritten. The old node should skip
normalization and peer penalties for that difference. Block validation
still uses the mined witness and the consensus rules the node understands.

Compare a received transaction against the selection above, including
its raw fallback. A node can decline a noncanonical presentation for
relay. A difference in encoder profile alone is no reason to penalize
a peer. Block download and compact-block reconstruction use the mined
witness and the consensus encoding rules.
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

## Rationale

The 128 KiB cutoff lets a validator keep a small program in one
buffer and use every byte of its prefix for matches. Above the cutoff,
limiting match distances to 16 KiB leaves space for execution to
retain routines much farther back. A short list of slot numbers
describes exactly which pages survive. The validator checks each read
without having to search for a placement or reproduce the encoder.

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
A streaming validator may use separate forward passes for commitment,
structural checks and execution. For a valid scheduled RegScript spend,
the [execution read rule](register-script.md#execution-page-reads)
allows one forward expansion during execution, even across loops and
backward calls. Each pass has the bound above. There is no additional
charge per page or per decode. RegScript still charges its ordinary
entry cost on the entire decoded program.

A 4 MB per-program cap alone would admit many decompressions in
one block. The expansion ratio bounds decoding and authentication
even for an unassigned version that succeeds without execution. Any
future assignment must also bound execution on expanded programs.

Tapscript limits signature operations with non-empty signatures.
Ordinary instructions such as `OP_RIPEMD160` can each process up to
520 bytes without a separate work debit. Allowing compact Tapscript
would increase the number of such instructions per block even if the
signature-operation budget stayed fixed. Requiring raw authentication
keeps their program bytes fully counted in block weight.
[BIP 342 resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

A successful decode performs at most `floor(D / 3)` match sequences.
The block count cap also limits entropy table rebuilds for highly
fragmented streams. One compressed block can build one Huffman table,
one FSE weight table and three FSE sequence tables. These are work
bounds. Worst-case validation time still needs measurement.

### Compression measurements

The [Recursive Stwo replay](studies/stark/deque_replay.py) verified
the same 224,896 bytes of proof and hints with two programs. The
[batched version](register-script.md#batched-calls) groups calls in
setup and in a routine that handles one query. Main repeats that
routine. The plain version spells out individual loads and calls.
Sizes include all framing. Times are
median decode times on a shared Apple M4 under concurrent load, excluding
authentication and execution.

| Layout | Decoded B | Program item B | Schedule B included | Witness B | Decode µs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Batched calls | 106,075 | 5,844 | 0 | 230,751 | 49.4 |
| Plain calls | 190,626 | 17,724 | 23 | 242,631 | 210.1 |

The batched program fits in the resident buffer. Plain calls need at
most 52 of 64 slots for the combined match and execution reads.
[Packed replay measurements](studies/stark/zstd16/README.md#packed-stwo-replay)

In the earlier 76-input RegScript playground study, compact Zstd
reduced 17 witnesses. The rest stayed raw.
[Per-input sizes](studies/stark/zstd16/sizes.csv) ·
[Earlier codec study](studies/stark/4half.md)

### Witness malleability

**Anyone can re-encode a signed program** when the leaf permits
compression. For example, the [signed spend test](demo/test_register_validation.py)
verifies the same signature with both raw and compressed presentations.
The txid, fee and decoded leaf stay fixed. The wtxid changes and both
witnesses can be valid. Physical weight changes with the encoded length.
Effective weight and fee rate can change too. With a sufficiently high
absolute allowance, an increase in excess weight can exactly offset the
bytes saved.

This permits wallets, relays and miners to improve compression after
signing. Committing to the transmitted bytes in the signature message
would remove that option and would leave spends requiring no signature
subject to the same malleability. A new encoding must still satisfy
all the resource, schedule and execution checks. Rejection of a variant
says nothing about the validity of another witness for the same txid.
[BIP 141 transaction IDs](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#transaction-id)

Nodes using the same relay profile and execution rules converge on
one presentation when all other transaction and witness fields match.
A separate identifier based on decoded bytes would require a new relay
agreement. Use the actual wtxid to request or identify an exact witness.
A miner selecting a different valid presentation can reduce compact-block
reconstruction hits at peers that hold the relay variant.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki) ·
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

## Verification

The [reference transport](demo/p2mr_transport.py) checks physical
size and authentication. The [Lean resolver](lean/RegScript/ReleaseTransport.lean)
proves that `0xc0` accepts exactly a bounded, directly committed item
for any decoder (`tapscript_raw`). The `resolve_iff` theorem gives both
directions for all versions, including compressed unassigned leaves.
The [C decoder](p2mr-program-compression/z16.c)
checks the compact layout, block contents and match sources. For
RegScript, pass the original witness and the separately decoded bytes
to [`rs_verify_spend`](interpreter/register_script.h). Its
[page checks](interpreter/pages.c) and the
[reference VM](demo/register_validation.py) enforce execution reads on
the original schedule even when all decoded bytes are resident.
Rebuilding a standard Zstd frame and passing a stock decoder is
insufficient to validate these rules.
[Transport tests](demo/test_p2mr_transport.py) ·
[Block and limit tests](studies/stark/zstd16/test.c) ·
[Frame reconstruction](studies/stark/zstd16/test_compact.py)

For every tagged item and physical size, [Lean](lean/RegScript/ZstdNativeDecode.lean)
proves that the C decoder model and the wire specification agree on
rejection or on every output byte and the full sequence trace. That
trace determines the [work bounds](lean/RegScript/ZstdDecode.lean) and
[each page’s last match read](lean/RegScript/ZstdPlan.lean). For a
fixed sequence of P2 blocks that decodes successfully, the [replacement
proof](lean/RegScript/ZstdRetapeItem.lean) checks another well-formed
tape of the same length. Either a match reads an evicted source and
fails, or the decoder reproduces the same bytes and sequence trace.

The [RegScript host](lean/RegScript/Scheduled.lean) also checks the
actual execution reads. Their [last uses](lean/RegScript/ZstdReadPlan.lean)
combine with the match table by taking the maximum for each page.
The [placement proof](lean/RegScript/ExecutionSchedule.lean) relates
these bounds to acceptance by the decoder and VM. The [packing proof](lean/RegScript/ZstdPack.lean)
covers all six-bit choices and the final padding bits.

An author may want one tape for every spend of a program. For fixed
blocks and in-bounds execution reads, [Lean](lean/RegScript/GoodSchedule.lean)
proves that a shared tape exists exactly when the union of the earlier
pages still needed at each arrival leaves room for the incoming page.
Each earlier page can be needed by a different execution. At a conflict,
64 such pages suffice, so at most 64 successful executions can witness
the obstruction. A match source needs no execution witness. Retaping
keeps the item length fixed. These authoring checks are optional.
Validation checks the supplied tape against the actual spend.

For example, suppose every successful execution reads in bounds and
all reads more than eight pages behind the furthest read so far fall
in the same set of at most 55 pages. Every P2 match source is at most eight
pages behind its destination. The 55 reserved pages, eight preceding
pages and incoming page fit together. This
[sufficient condition](lean/README.md#when-a-shared-tape-is-guaranteed)
allows forward slices and repeated calls. Smaller match distances or
earlier last uses can allow [other layouts](demo/README.md#laying-out-a-large-program).

The [entry point proofs](lean/RegScript/ZstdABI.lean) cover the size
query, resident output, P2 page delivery and the match lifetime table.
Lean generates the decoder functions and constant tables. The kernel
checks each function against the typed syntax imported from Clang. The
[slot proof](lean/RegScript/ZstdNativeOutput.lean) checks the generated
lookup against the parsed C function. It proves which slot the decoder
selects and whether the selected load fits the schedule.
The [review guide](lean/PROOF_TRUST.md) identifies the remaining
handwritten interpretations. [Differential tests](lean/check_zstd.py)
also compare the compiled decoder with Lean.
[Proof scope](studies/stark/zstd16/README.md#what-lean-proves)

## Backward Compatibility

Raw P2MR spends retain their leaf commitment and execution rules under
the common encoding rule. Once literal-leaf authentication is active,
accepting a witness that opens the committed root only after
decompression expands consensus validity. Co-deployment with BIP 360
is therefore required for the common encoding rule. Register Script
can activate later because the common rule already authenticates
compressed programs for unassigned versions.

The separate [opt-in hash leaf](#opt-in-hash-leaf) uses ordinary
BIP 360 Merkle authentication.
Assigning its execution rules to an unused leaf version can be
activated as a subsequent soft fork. Wallets must wait for those rules
to activate before funding a leaf of that version. `V_PROGRAM_HASH`
has no assigned value in this draft.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Alternatives

### Independently compressed frames

Independent 16 KiB frames allow arbitrary seeks. They can encode
a spend that needs more than 64 live pages and where the raw program
would push the transaction over its weight limit. For example, after
the decoder reaches page 64, a call may still read all of pages
0 through 63. Repeated seeks would also require bounds on repeated
decoding work. The draft keeps a single large compressed format and
allows raw programs at any size subject to the ordinary limits.
Authors relying on compression should check all intended spending
paths before funding. A different match parse can help with excessive
match lifetimes, but cannot fix excessive execution lifetimes alone.

### Other ways to describe lifetimes

Encoding the extra lifetime `last[p] - p` avoids negative values.
In the earlier plain-call study it took 110 bytes, versus 35
bytes for slot choices. Requiring pages to expire in arrival order would keep every
intervening page alive when an early routine runs late. That replay
would need 220 KiB. Retiring parts of pages or sharing slots between
identical live pages would complicate addressing. The measured benefit
was small for partial retirement and zero for page sharing.
[Comparison and reproduction](studies/stark/page-scheduling.md)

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

A byte grammar can describe the program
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
a frame boundary. Compact Zstd allows matches across page boundaries
and provides backward reads only while the source page is live.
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
use `X` verbatim, regardless of its first byte. A mismatch for inner
version `0xc0` fails the input. For any other inner version on a
mismatch, try the
[compressed program format](#compressed-program-format) and stream its
output into SHA256. Require the decoded digest to equal `H` and the
decoder to finish successfully before applying the rules for `v`,
including any early-success rules. A malformed encoding or a second
digest mismatch fails the input.

Initially, `v = 0xc0` selects raw Tapscript. For an unassigned inner
version, validation succeeds after the commitment and decoding checks,
following the P2MR upgrade convention. Script positions refer to the
decoded program. For a witness-derived execution budget, use the
serialized size of the witness with `X` replaced by an empty item.
For Tapscript signatures, the sighash extension uses the outer
`tapleaf_hash` above and the code separator position in `P`.
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation) ·
[BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#common-signature-message-extension)

## Test Vectors

These examples give complete program items in hexadecimal. They
assume a raw authentication miss for a version other than `0xc0`
and sufficient physical witness size, except where stated otherwise.
Spaces and line breaks separate bytes for display.

### Resident items

| Item | Expected result |
| --- | --- |
| `04 29 18767e5101007b1c16` | `76 7e` repeated 20 times, then `51` |
| `04 10 816100` | 16 copies of `61` from run-length literals |
| `04 10 81618000` | Reject a two-byte zero sequence count |
| `04 13 816180015410000002` | 19 copies of `61` using a two-byte positive count |
| `04 10 024101801f55550100` | `00 01` repeated eight times, ignoring an unused low nibble |
| `04 1d 660003801001000100010004040401015406001401` | 29 zero bytes, empty fourth Huffman output |
| `04 fd1000 816100` | Reject nonminimal CompactSize |
| `04 10 81610000` | Reject a trailing byte |
| `05 10 816100` | Reject an unknown selector |

For the first item, `18` introduces three raw literals `76 7e 51`.
The single sequence emits the first two and copies 38 bytes at
distance two. The unused literal `51` follows the match.

### Scheduled item

Let `P` be `41 42` repeated 65,541 times. The decoded length of
131,082 requires at least 8,193 physical witness bytes. The following
100-byte item tests decoding and commitment independently of execution.

```text
04 fe0a000200 00
5400001041420100fb3fde6101
3c0000000100fd1f7f81
3c0000000100fd9f0740
3c0000000100fd9f0740
3c0000000100fd9f0740
3c0000000100fd9f0740
3c0000000100fd9f0740
3c0000000100fd9f0740
3d000008410100051002
```

Page 64 takes slot 0. Changing the choice at offset 6 to any byte
through `3e` leaves page 63 available for the final match. Choosing
`3f` overwrites that source and must fail. Values `40` through `ff`
have nonzero padding and must fail. The same item at `W = 8192`
exceeds the expansion bound.

```text
SHA256(P)  = 3dd53cfc438f7349c78c9f122f2f5054ef751d30400a76c9f227e61cd3ffa400
TapLeaf da = e24d8bfd65161b63d8abd4cc979baa7b18f07a4e9d89f45a921955a78f22ccd8
```

### P2MR commitments

For a spendable Tapscript example, let `P` be 31 `OP_NOP` bytes (`61`)
followed by `OP_TRUE` (`51`). The raw item is exactly `P`. The canonical
encoder produces `04 20 1061510100221002`. At depth
zero with control block `c1` and no arguments or annex, the serialized
witnesses occupy 36 and 14 bytes respectively. The 36-byte raw witness
opens this leaf. Reject the 14-byte witness before decoding.

```text
TapLeaf = 93479595b5c48351c9bb1d9aa446c427cfb7024400e4de5aa25f3075519b1d1a
```

For an unassigned version `ce` and control block `cf`, both
presentations authenticate against the following leaf.

```text
TapLeaf = 05a17d3e6249552271eaba1c5246badefe478f9b0552b219087e930ecb978df3
```

For the separate hash-leaf alternative, take `ee` as the illustrative
outer version and `c0` as the inner one. Accept the 70-byte raw
witness and reject the 48-byte compressed witness.

```text
H       = 34498fb521d4d121e3c3f268dc1370336928a804a06830bb3fa54ce8dc2f9317
TapLeaf = cf3afa966d3b16617f9eae8e8aa6581afc3c41b3ecb8c72861d3abfcfcd8a840
```

## Provenance

The block format follows [Zstandard](https://www.rfc-editor.org/rfc/rfc8878.html).
The C implementation adapts the [educational decoder](https://github.com/facebook/zstd/blob/v1.5.7/doc/educational_decoder/zstd_decompress.c)
under its [BSD license](p2mr-program-compression/LICENSE).

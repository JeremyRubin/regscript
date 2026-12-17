```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: 4HALF and 4HALF-P2 Compression for P2MR Programs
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
bytes, including the compression tag. Through 128 KiB of decoded code,
the compressed item is one tagged 4HALF stream. Larger compressed
programs use **4HALF-P2**, which prefixes that same stream with a
schedule for reusing 64 slots of 2 KiB each. This keeps long-distance
matches available in one forward pass. The schedule can depend on the
spend, leaving the committed program unchanged.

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
   Pass the authenticated form (raw, 4HALF or 4HALF-P2) and any
   schedule along with `P`. Raw authentication takes precedence even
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
before allocating output or decoding the stream.

| Selector | Codec | Permitted top-level `D` | Body after the selector |
| --- | --- | ---: | --- |
| `04` | [4HALF](#4half) | 0–131,072 | One 4HALF stream |
| `05` | [4HALF-P2](#4half-p2) | 131,073–4,000,000 | Three-byte length, slot choices and one tagged 4HALF item |

These ranges apply only to the outer P2MR selector. Every leaf checks
the 4HALF-P2 schedule for compression matches. A leaf can impose
additional checks on execution reads, as [RegScript does](register-script.md#execution-page-reads).
For either form, authenticate the **entire** decoded output before
applying any leaf rule, including early success.

### 4HALF

A tagged 4HALF item is the byte `04` followed by one stream in Julian
Moik's stage 4H format. Bit positions start immediately after `04`.
The same definition applies inside 4HALF-P2.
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
Inside 4HALF-P2 this length must match the outer program length.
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

A simple 4HALF encoder can emit any program within the size limits
without matches. Give meta symbols 0, 1 and 8 widths 1, 2 and 2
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

Literal-only streams have no match dependencies. Large programs
still need a schedule that meets the leaf's execution rules.
The [relay encoder](#deterministic-relay) searches for shorter streams.

### 4HALF-P2

Partition the decoded program into consecutive 2,048-byte pages,
numbered from zero. The last page can be short. A page owns a whole
slot from its arrival until the next page assigned that slot.

```text
N       = ceil(D / 2048)
T       = ceil(6 * (N - 64) / 8)
item    = 05 || uint24le(D) || choices[T] || 04 || stream
page(x) = floor(x / 2048)
```

Read all 24 bits of the unsigned little-endian length. After exactly
`T` schedule bytes, require a complete tagged [4HALF](#4half) item.
Require its 22-bit decoded length to equal `D` before decoding. Apply
4HALF's ordinary history, distance, padding and exact end rules across
the whole program. There is no restart at a page boundary. The inner
`04` never invokes raw authentication or another wrapper.

#### Slot choices

Use 64 slots numbered 0 through 63. Page `i < 64` occupies slot `i`.
For each subsequent page in order, read one six-bit unsigned slot
number from `choices`, low bit first, with the same bit order as
4HALF. Any unused high bits of the last schedule byte must be zero.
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

For each 4HALF match at distance `d`, apply the following check to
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
bytes as one program. [Worked boundary example](#worked-4half-p2-item)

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
backward calls and loops directly. Even a resident validator must
check 4HALF-P2 match lifetimes. The decoded code buffer is separate
from the RegScript memory arena and interpreter workspace.
[Native C API](p2mr-program-compression/four_h.h)

For 4HALF-P2, a streaming decoder needs 64 × 2,048 = 131,072 bytes
of decoded page storage. Match sources and destinations use the same
pool. The schedule, Huffman tables, counters and VM state are extra.
The final short page occupies one slot. At 4,000,000 bytes there are
1,953 full pages and a 256-byte tail. The 1,890 explicit six-bit
choices take 1,418 bytes. A validator deriving `end` can use 1,954
two-byte entries (3,908 bytes) and 64 two-byte current page numbers.
Only the packed choices travel in the witness. A streaming reader can
instead look up a page's slot directly and check its current occupant.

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

#### Canonical 4HALF-P2 candidate

Run the canonical 4HALF encoder once on the entire program. Build
`last[p]`, the last decoder page that requires page `p`, starting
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
pack the choices as in [4HALF-P2](#4half-p2). Consensus checks the
supplied choices directly and accepts any schedule satisfying the
read rules. [Reference planner and checker](demo/page_schedule.py)

#### Selecting the transaction

For each authenticated program, choose the candidate specified by the
[top-level length ranges](#compressed-program-format).

Form the normalized transaction as follows. For each compressible input,
use its tagged candidate if it exists, is strictly shorter and meets
the expansion limit at the resulting input witness size. Use the raw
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
check or page choices. The upgraded node can now need pages that
the old node would have overwritten. The old node should skip
normalization and peer penalties for that difference. Block validation
still uses the mined witness and the consensus rules the node understands.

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

**4HALF-P2** names the 2 KiB page size. The cutoff lets a validator
with 128 KiB of decoded storage retain small programs intact. For a
larger program the encoder knows the match sources and can observe the
spend's calls and branches. A short list of slot numbers describes
exactly which pages survive. Validators need neither a search for a
placement nor a model of the encoder's heuristics.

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
structural checks and execution. For a valid 4HALF-P2 RegScript spend,
the [execution read rule](register-script.md#execution-page-reads)
allows one forward expansion during execution, even across loops and
backward calls. Each pass has the bound above. There is no additional
charge per page or per decode. RegScript still charges its ordinary
entry cost on the entire decoded program.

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
programs on the same Recursive Stwo proof. The batched version groups
routine calls using [`BATCH`](register-script.md#batched-calls).
The plain version spells out argument loads and calls. Item sizes include all
selectors, lengths and slot choices. Both replays reproduce the
same ordered hash transcript as execution on resident code.

| Program | Decoded bytes | Transport | Item bytes | Schedule bytes | Execution ticks |
| --- | ---: | --- | ---: | ---: | ---: |
| Batched | 107,297 | 4HALF | 5,871 | 0 | 720,814 |
| Plain calls | 224,222 | 4HALF-P2 | 18,970 | 35 | 709,312 |

The plain-call stream needs at most 63 live pages (126 KiB) for
its matches and this spend. At 4 KiB per page it would need 132 KiB.
Smaller pages fit but cost more to describe. Independent 16 KiB frames
took 21,483 bytes. [Page sizes and lifetime measurements](studies/stark/page-scheduling.md)

The earlier corpus used a 107,333-byte verifier and a 5,867-byte
tagged item. Its proof and hints contribute 224,896 bytes. The same
encoder produced 15,322 stream bytes for GSR with function macros and
16,540 stream bytes for inline GSR. Those two whole-stream measurements
are codec comparisons. The programs exceed the cutoff and require a
valid schedule to use compressed transport. On an Apple M4 the native
decoded-buffer study measured 48.8 µs for this RegScript stream and
149.0 µs for the earlier 18,901-byte plain-call stream. These
timings cover the decode into a reused buffer. TapLeaf authentication,
VM execution and wallet encoding have separate costs.
[Programs and commitments](studies/declared-deque-results.md) ·
[Decode samples](studies/normalized-ops/decode.json) · [4HALF corpus](studies/stark/ladder/README.md)

#### Comparing codecs under the same page limit

We tested six codecs on the 107,297-byte batched and 224,222-byte
plain-call programs above. This draft specifies 4HALF and 4HALF-P2.
The other item sizes are projections for design review. Each plain-call
item adds 40 bytes for both selectors, the decoded length and the schedule.
Batched items include a selector and, for codecs without a decoded
length in the stream, three bytes for that length.

| Codec | Batched item B | Batched decode µs | Plain item B | Plain decode µs | Plain peak pages |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4HALF | 5,871 | 50.1 | 18,970 | 150.3 | 63 |
| Zstd 20 | 5,793 | 15.5 | 16,419 | 71.0 | 64 |
| Zstd 20, 32 KiB | 6,085 | 20.6 | 17,586 | 67.0 | 63 |
| Zstd 20, 16 KiB | 6,185 | 24.6 | 17,657 | 72.7 | 61 |
| LZMA1, 192 KiB | 5,463 | 155.1 | 12,367 | 426.3 | 64 |
| LZMA1, 16 KiB | 5,615 | 160.4 | 12,995 | 448.0 | 62 |
| Brotli 11 | 5,546 | 62.2 | 15,503 | 136.8 | ≤62 |
| DEFLATE | 6,714 | 22.1 | 22,773 | 71.8 | 64 |
| LZ4-HC 12 | 8,728 | 4.5 | 33,919 | 16.4 | 64 |

Zstandard level 20 saved 2,551 bytes on plain calls and 78 bytes on
batched calls. The plain-call saving is 13.4% of the program item and
1.05% of the full witness. The batched saving is 0.034% of the full
witness. With a 16 KiB window, Zstd still produced a smaller plain-call
item than 4HALF and decoded it faster while leaving three slots free.
LZMA1 gave the smallest items and took the longest to decode.

Peak pages include both compression history and execution reads.
Brotli uses a conservative window bound. We changed eight matches
in the plain-call LZ4 block to fit, adding five bytes. Decode times
are medians for native decoding into a resident buffer on an Apple M4.
They exclude schedule checks, authentication and VM execution. The 64
slots cover decoded pages only.

This draft keeps one inner decoder with [bounded tables and work](#fixed-memory-decoding)
for both compressed forms. A [restricted Zstd prototype](studies/stark/zstd16/README.md)
uses the entire decoded prefix for programs up to 128 KiB and reads
matches from scheduled pages within a 16 KiB window above that size.
Evaluating it for consensus still requires agreement on rejection
rules, a worst-case work budget and testing with authentication and
execution interleaved.
[Codec choice, full witness sizes and replay](studies/stark/p2-codecs.md#choosing-a-consensus-decoder) ·
[Measurements and page lifetimes](studies/stark/p2-codecs.csv)

#### Compression on small programs

The largest RegScript program in the [playground study](studies/stark/playground-codecs.md)
is 598 bytes. None needs a schedule. Across 55 signed spends, raw was
smallest on 29. Keeping raw whenever compression did not help, 4HALF
saved 559 of 122,733 witness bytes, Zstd 20 saved 692 and LZMA1 with
a 192 KiB dictionary saved 1,025. Choosing the smallest result from
all nine profiles per input would save another 29 bytes over LZMA1.

On the same 55 programs, native decoding averaged 2.58 µs per item
for 4HALF, 0.31 µs for Zstd 20 and 3.75 µs for LZMA1 with a 192 KiB
dictionary. These warm timings include candidates that would stay raw.
The [sizes](studies/stark/playground-codecs.csv) and
[encode and decode timings](studies/stark/playground-timings.csv)
cover all 75 playground examples.

The language can already express repetition compactly before compression.
For example, RegScript's [`CHAIN`](register-script.md#op-chain) encodes
many hash steps in one instruction. Across [54 matched spends](studies/stark/playground-codecs.md#which-language-gives-the-smaller-witness),
4HALF saves an average of 51.79% of GSR program bytes and 2.39% of
RegScript program bytes. RegScript still has the smaller full witness
in 39 pairs and GSR in 15. Trying each of the nine profiles on both
sides with raw fallback never changes which language wins a pair.

In the 28 hash-based signature examples, raw RegScript beats even the
smallest tested GSR witness by a median of **508 bytes**. On those
same spends, choosing the smallest RegScript witness across profiles
saves a median of **6.5 bytes** over 4HALF with raw fallback.
GSR sizes are P2MR projections. Four large GSR examples outside this
subset stay raw because the tested candidates exceed the expansion limit.
[Savings by program size](studies/stark/playground-bands.svg) ·
[Per-example sizes and timings](studies/stark/playground-pairs.svg)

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
against Moik’s pinned Python decoder. The [reference transport](demo/p2mr_transport.py)
checks the wrapper, size bounds, slot choices and match lifetimes.
The [schedule proof](lean/RegScript/PageSchedule.lean) covers placement
given last uses. The native decoder and the correspondence theorem
below cover the inner 4HALF codec.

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
On the plain-call replay it took 110 bytes, versus 35 bytes for slot
choices. Requiring pages to expire in arrival order would keep every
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
a frame boundary. 4HALF-P2 allows references across page boundaries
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

### Worked 4HALF-P2 item

Let `P` be 131,074 copies of byte `41`. These two items decode to
the same program. They test transport and authentication independently
of execution. The minimum physical witness size is 8,193 bytes.

```text
05 020002 00 04 020082030100000000206dfec3ed1123ffffff1f
05 020002 01 04 020082630100000080416cf3979a5d7a997485ff8fff7fff7f
```

Both have 65 pages and one schedule byte. The first is the canonical
candidate without execution reads. The second emits a literal, two
65,535-byte matches at distance 1, and a three-byte match at distance
131,071. That last match copies offsets 0, 1 and 2 to offsets
131,071, 131,072 and 131,073. Slot 1 is overwritten just before the
second copied byte, leaving page 0 available. Choosing slot 2 instead
also works. Changing the second item's choice to `00` fails because
it evicts page 0 too early. Setting either high padding bit fails on
both items.

```text
SHA256(P)  = acc4b53205484487b34e04fbb2571f4b352daeb8000ae09ce52c3b3561727c47
TapLeaf da = 842c39449ba8c75cb68fc7460441aad50c3e49fbe9a0a100ed10a7f6d9490f0f
```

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
4HALF-P2 envelope and the physical-witness expansion limit. [Original
description and example][4h] · [Moik’s decoder][decoder]

[4h]: https://gist.github.com/jmoik/cd5afdebf111c76b868802fc37c719f4/bd9c93784f80b702fe3e52e247cece12091fdfdd
[decoder]: https://gist.githubusercontent.com/jmoik/cd5afdebf111c76b868802fc37c719f4/raw/0cbbed589f6999746f178786e2201c61d8a69dca/s4h_header.py

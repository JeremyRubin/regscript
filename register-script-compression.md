```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Framed Program Compression for P2MR Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: P2MR Register Script
```

## Abstract

This optional extension lets a Register Script leaf carry its program in
independently decodable LZ4 frames. The wire representation determines
the TapLeaf hash and witness weight. The decoded representation determines
the instructions. Frame indexing and expansion draw from the input's
existing work balance.
[Base Register Script draft](register-script.md)

## Deployment

This extension can be activated separately from Register Script. Under
the base rules, `f4` at an instruction boundary is a `SUCCESS` marker.
After extension activation, a leading `f4` in an authenticated
`V_REGISTER` program item selects `OP_DECOMPRESS`. A malformed envelope
fails the input. Other outer program items follow the base rules.
The decoded bytes are ordinary bytecode. In that bytecode, `f4` at an
instruction boundary retains its `SUCCESS` meaning.

The extension restricts a subset of spends the base rules accept.
Wallets must wait for extension activation before relying on compressed
leaves for authorization. After activation, all validators enforcing
the extension apply the same rules. Wallets may still use raw leaves.

## Wire format

Authenticate the exact witness program item under the normal TapLeaf
commitment before processing the envelope. The transaction signature
digest commits to that same TapLeaf hash.

| Field | Encoding |
| --- | --- |
| Tag | One byte `f4` |
| Decoded length `D` | Four bytes, unsigned little-endian, at most 4,000,000 |
| Frame size exponent `s` | One byte, either 14, 15 or 16 |
| Frame records | Exactly `ceil(D / 2^s)` records, in decoded program order |

Each record begins with a four-byte unsigned little-endian word. Bit 31
selects raw bytes. The low 31 bits give the nonzero payload length `E`.
Exactly `E` bytes follow. All frames except the last decode to `2^s`
bytes. The last decodes to the remaining length. A raw payload must
already have its frame's exact decoded length. There are no trailing
bytes after the final record. A zero-length program has no records.
The base physical witness size limit still applies.

A compressed payload is one LZ4 block with fresh history. Read a token
whose high nibble is the literal length code and whose low nibble is the
match length code. Each length code of 15 requires extension bytes. Add
each extension byte to the length and continue while that byte is 255.
The first byte below 255 ends the extension. Copy the specified literal
bytes from the payload.

If there are bytes left after the literals, read a two-byte unsigned
little-endian match distance. Require it to be in
`1..min(16,384, bytes already decoded in this frame)`. The match length
is four plus the match length code, including any extension. Copy from
that distance behind the current output, advancing one byte at a time
so a match may reuse bytes it just produced. At least 12 decoded bytes
must remain before a match starts, and the match must leave at least
five bytes for final literals.

The final sequence ends after its literals. It consumes the payload
exactly and brings output to the declared frame length. If a match
preceded it, the final sequence contains at least five literals.
The match nibble of a literal-only final sequence is unused.
Reject truncated fields, output overruns and invalid distances.

## Work accounting

The input starts with the base `656 + 4W` balance. Here `W` is the
physical serialized witness size with the framed program item. The tag
does not incur an instruction dispatch. Debit one unit per frame record
when indexing the envelope, including raw records.

A compressed frame expansion debits

```text
ceil(encoded payload bytes / 8) + ceil(decoded frame bytes / 8) + sequences
```

The byte charges are due before expansion. Debit one unit before
processing each LZ4 sequence, including the final literal-only sequence.
An unaffordable charge fails the input. A 4 KiB payload that decodes to
16 KiB in 20 sequences costs 2,580 units per expansion, plus the record's
one-time index debit.

Use one logical resident frame per input. Initially the slot is empty.
Accessing the resident frame has no extra charge. A miss replaces it
and charges for expansion if the new frame is compressed. A raw frame
takes the slot and is served from its witness bytes. Implementations can
retain more data and must compute the same debits as this logical slot.

During the structural scan, visit all frames once in increasing order.
Scan under the base bytecode rules. After finding `SUCCESS`, finish
validating all frame payloads and paying their charges before accepting.
If the scan completes without a marker, execution starts at decoded
offset zero with the last visited frame still resident.

During execution, visit frames covering an instruction's header and
operands in ascending decoded offset order. For `IF` and `REPEAT`, read
the control header and operand fields at entry. Read each selected body
as it executes. Skipped bodies do not require execution reads. Branch
targets and loop back edges are decoded offsets. This allows a loop to
pay for the same compressed frame again after eviction. For
`SIGSITE here` and `SIGSITE here register`, make an additional forward
visit to every decoded frame through the same logical slot. Charge the
base signature-site debit using the decoded program length. The
signature-site index follows the base bytecode rules.

## Rationale

The declared decoded size `D` lets a validator enforce the program
limit up front and compute the exact output size of each frame,
including the last one. It can debit the output charge before decoding
and reject any frame that produces a different number of bytes. A
decoder could discover the size as it runs, but it would need another
rule for charging output as it is produced.

The exponent `s` lets the reader map a decoded offset `pc` to
frame `pc >> s`. It can then jump to that frame's indexed record and
restart with fresh history. Fixing a single frame size would save one
header byte. Carrying the exponent lets the spender choose among the
supported sizes to trade compression for decoder memory and refill
work. Each record still carries its encoded payload length so the
reader can find the next independent block without decoding the current
one.

## Resource usage

A validator can borrow the encoded bytes from the witness, index frame
starts, and decode into a single reusable buffer of `2^s` bytes. The
buffer also provides the match history, so a separate history buffer is
unnecessary. At the 4,000,000-byte decoded program limit, the smallest
frame size gives at most 245 index entries. The prototype uses a 16,
32, or 64 KiB decoded-frame buffer plus about 1.6 KiB of metadata and
scratch space, including storage for operands that cross a frame
boundary. These figures exclude the witness and ordinary interpreter
workspace. [Reference frame reader](studies/stark/lookback/lookback_vm.inc)

The consensus rules fix the decoded bytes, rejection conditions, and
the work debited for each logical frame visit. In particular, the one
logical resident frame determines when a miss incurs a charge. A
validator can retain several decoded frames or the full program in
memory and still has to charge each logical refill at the same point.
This keeps acceptance independent of the validator's physical cache.
Independent frames give a bounded-memory implementation a place to
restart decoding when control flow revisits an evicted frame.

In the matched Apple M4 comparison, the 16 KiB-frame prototype took
about 1.6 times as long as whole-leaf LZ4 and about 36–37% as long as the
GSR verifier. The whole-leaf prototype held about 882 kB of decoded
program bytes. The frame-cache prototype traded some validation time
for bounded decode storage. The 16 KiB cache also used one quarter of
the storage of the 64 KiB cache, at nearly the same measured latency
and a cost of 5,382 additional funded weight units. Frame resets can
reduce compression, and refill debits can require more witness funding.
Wallets can compare fully funded spends, including any annex, before
committing to a leaf.
Small programs can grow from the frame headers alone.
[Matched memory, timing and weight measurements](studies/stark/lookback/README.md#stwo-results)

### Rewindable frame reader

The runnable Python reader indexes the envelope, borrows payload views
from the witness, and decodes into a single reusable buffer. Run the
two-frame example from the repository root. It gives the reader a
starting work balance of 5,000 units and accesses a compressed frame
twice, then a raw frame, then the first frame again.
[Python reader and LZ4 decoder](studies/stark/lookback/frame_reader.py)

```sh
python3 -B studies/stark/lookback/frame_reader.py
```

```text
Indexing charged 2 work units.
first read: A, 2060 work units
cache hit: A, 0 work units
raw frame: B, 0 work units
rewind: A, 2060 work units
```

The example implements the frame reader. The full verifier also
authenticates the witness, derives the work balance, and walks the
program. Its walker uses the same reader for the scan and execution.
Passing an earlier offset to `frame_at` reuses the resident frame or
refills the same buffer from that frame's record. Consume the returned
view before another frame access. If an operand straddles two frames,
copy its first fragment to operand scratch before fetching the next
frame.
[Complete C reader](studies/stark/lookback/lookback_vm.inc) ·
[Incremental LZ4 decoder](studies/stark/lookback/lz4.c)

## Denial of service

The encoded and decoded size limits bound the size of the input and
the range addressed by the interpreter. A frame has a fresh history,
a declared output size, and a maximum backward distance of 16 KiB.
Validate lengths against the remaining input and output before copying,
and check each match distance against the history already produced.
The structural pass validates every frame payload, including frames
after a `SUCCESS` marker. These checks keep a malformed frame from
supplying bytes to the interpreter or bypassing validation.

A small encoded program can expand into many more bytes. A loop or
signature-site scan can also cause the same compressed frame to expand
repeatedly. The logical refill charges account for both effects. Every
compressed expansion pays for its encoded bytes and declared output
before decoding, and every sequence draws from the remaining budget.
The block ceiling of 16,000,000 work units therefore bounds compressed
output across all charged expansions to 128,000,000 bytes per block.
Indexing, encoded-byte charges, sequence charges, and VM execution all
reduce the reachable total. A smaller wire encoding supplies less
initial credit. [Base work budget](register-script.md#work-accounting)

Each layout query pays `ceil(decoded length / 8)` before scanning. This
bounds the structural scanning done by repeated queries, including a
query that eventually rejects. The layout sweep also visits trailing
frames whose operand bytes the signature-site scanner skips. Those
visits determine the work debit and resident frame across
implementations. [Layout work proof](lean/RegScript/CSourceLookbackSigSite.lean)

On an Apple M4, the experimental one-frame implementation exercised
refills between 16, 32 and 64 KiB frames. Near-budget workloads with
long distance-two matches decoded about 125–126 MB in 96–98 ms.
Workloads with dense four-byte matches decoded about 34 MB in 56–58 ms.
These are medians of five prototype checks including fixture setup and
commitment checking. The prototype used wider loop bodies for the
stress test. The figures cover those workloads. Mixed operations,
late rejection and other hardware still need validation measurements.
[Block-scale refill measurements](studies/stark/lookback/README.md#block-scale-validation) ·
[Base pricing calibration](studies/pricing/README.md#block-scale-measurements)

## Verification

The total Lean LZ4 block decoder either rejects or returns exactly
the declared output length within the block limit. A valid encoder
match plan round-trips to the original bytes within its sequence
budget, including overlapping copies. The round-trip theorem assumes
the plan describes the input at each chosen offset. The heuristic C
match search has a separate obligation to produce such a plan.
[Block decoder and round-trip proof](lean/RegScript/LZ4Block.lean)

`CSource.LZ4.decode_refines` connects the incremental C decoder's
source model to the block decoder for backed, disjoint buffers and
every schedule of positive pull limits. The proof checks termination,
output or rejection, and that match copies read initialized history.
Lean checks that the full C function bodies printed by Clang match the
source definitions used in the proof. A full-frame pull either rejects
or reaches `DONE` in one call with the decoded bytes in the cache.
The source-linked index model checks the offset array bound, exact
payload slices and one unit of work per indexed frame. The compressed
refill proof composes the byte debit, single pull and sequence debit.
A validated block yields the same bytes and sequence charge whenever a
later refill can afford it. For a given trace of frame requests and VM
charges, the meter proof accounts for hits, evictions and rewinds.
Given the decoded frames, the reader proof equates a bounded read with
the corresponding contiguous program slice and derives its meter events
for structural scans and execution. The structural proof covers the
patched scanner's opcode classification, read limits, nesting guards
and termination. In the source model, a successful structural scan
has the work and cache effects of one ordered frame sweep. The proof
of the layout `SIGSITE` charge covers operand reads, the decoded-length
debit, and the ordered sweep through the final frame. The framed loop
proof accounts for header and body-length charges and carries the cache
and meter through every ordinal of a supplied body. The IF proof covers
the CompactSize operands and entry into the selected range. The `CONST`
proof covers materializing a literal after paying its decoded size. The
`LOADCURVE` proof covers copying the descriptor to a machine-owned
buffer and passing its bytes to a provider that satisfies the base
contract. The execution bound uses the dispatch debit and nonempty loop
bodies to account for range exits and back edges. The receipt proof
connects witness admission, the index debit, and a logical decoded view
built from the original frame payloads. A missing frame prevents the
structural sweep from completing, including after a `SUCCESS` marker.
When the scan completes normally, the receipt proof takes execution as
an input. Replay tests exercise the cache and walker together,
including malformed frames.
[Incremental C refinement](lean/RegScript/CSourceLZ4Pull.lean) ·
[Frame index and refill proofs](lean/RegScript/CSourceLookbackIndex.lean) ·
[Reader and preflight traversal proofs](lean/RegScript/CSourceLookbackRead.lean) ·
[Refill tariff and trace meter proofs](lean/RegScript/LookbackMeter.lean) ·
[Metered reader and operand trace](lean/RegScript/CSourceLookbackSchedule.lean) ·
[Structural scanner and frame sweep](lean/RegScript/CSourceLookbackScan.lean) ·
[Signature-site meter](lean/RegScript/CSourceLookbackSigSite.lean) ·
[Metered loop and visits](lean/RegScript/CSourceLookbackRepeatEntry.lean) ·
[Branch entry](lean/RegScript/CSourceLookbackIf.lean) ·
[Literal reads and charges](lean/RegScript/CSourceLookbackConst.lean) ·
[Curve descriptor](lean/RegScript/CSourceLookbackCurve.lean) ·
[Execution bound](lean/RegScript/CSourceLookbackExecution.lean) ·
[Framed admission and receipt](lean/RegScript/CSourceLookbackAdmission.lean) ·
[Frame images and marker receipt](lean/RegScript/CSourceLookbackImage.lean) ·
[Layout and receipt projection](lean/RegScript/CSourceLookbackPasses.lean) ·
[Codec checks and reproduction commands](studies/stark/lookback/README.md#codec-proofs-and-tests)

## Copyright

This document is licensed under BSD-3-Clause.

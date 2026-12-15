# RegScript Base

RegScript Base is a proposed reference semantics for Register Script. Each
derived opcode has a definition written as a smaller register program,
called its *context*. A validator could run the context literally. The C
interpreter could keep its direct implementation once we prove that both
compute the same public transition. A spend commits to ordinary RegScript
bytes and pays the ordinary tariff in either case.

## Executable boundary

The unit of comparison is one instruction of the declared-bank leaf
(`0xda`), with its original operands, site and work balance. There are
two executable levels in Lean:

- **Outer machine.** `ReleaseInterpreter.run host program stream remaining`
  parses the directory, scans the code and executes admitted instructions.
  Its state includes the fifteen registers, shaped banks, stream, work
  and diagnostic counters, selected curve and signature-site cache.
  The public verifier surrounds this body with transport, authentication
  and funding. [Interpreter](../lean/RegScript/ReleaseInterpreter.lean) ·
  [State and effects](../lean/RegScript/ReleaseMachine.lean)
- **Private computation.** `BaseContext.run body frame` returns a final
  bit frame or failure. A frame has a statically fixed number of bits.
  Literal assignment and NAND write one bit, with both inputs read before
  the write. Sequence propagates failure, branch reads one bit, and
  repetition executes a body exactly its literal count. Skip and reject
  are the two terminal cases. The caller initializes the frame and
  selects output bits. A checked data-dependent read can be expanded
  into branches over fixed positions. This may be expensive but adds
  no primitive. A six-bit example proves XOR for arbitrary input and
  scratch bits. [Executable kernel and proof](../lean/RegScript/BaseContext.lean)

For a replacement, keep the outer handler's ordered reads, checks,
debits and writes. At a pure calculation, encode the resolved values
into a frame, run a closed Base body, decode its result, and resume the
handler. Represent a bounded byte string by a length and a payload.
Represent a fallible calculation by rejection or a successful output,
including the successful boolean false. Larger definitions can compose
smaller ones by inlining with private scratch registers. Only the XOR
bit body below the outer machine has been formalized so far.

## Operation inventory

Each row gives the proposed reduction and the observable condition it
must preserve. Instructions sharing a row reuse a helper. The release
definitions remain the executable source for exact operand sequencing
and debit points. [Ordinary instructions](../lean/RegScript/ReleaseOrdinary.lean) ·
[Policy instructions](../lean/RegScript/ReleasePolicy.lean) ·
[Wire specification](../register-script.md)

| Values and encoding | Base calculation and caller effects |
| --- | --- |
| CONST, MOVE | Copy a bounded value. CONST takes a framed literal from code. MOVE resolves a scalar, which can charge for reading a bank. Both use ordinary result destinations. |
| READ, ARG | Advance the stream by a checked length. READ takes a nonzero byte count. ARG consumes a shortest-form CompactSize length and permits lengths from zero through 520. |
| LOAD32, LOADCOMPACT | Consume four little-endian bytes or one canonical CompactSize respectively. Return an eight-byte big-endian word, including for zero. |
| PACKCOMPACT | Require a word. Choose the shortest CompactSize tag and emit its little-endian payload when required. |
| PACK, UNPACK | Select minimal signed-magnitude Script number, unsigned little-endian, or unsigned big-endian. Preserve the nine-byte signed minimum, empty zero, unsigned input padding and rejection of invalid formats. |
| SIZE, EQUAL, VERIFY_EQUAL | Encode length as a word, or compare length and all live bytes. EQUAL returns a canonical boolean. VERIFY_EQUAL asserts equality with its scalar or inline literal and has no destination write. |
| JOIN | Resolve vector groups in order and copy the segments in order. Bound the total at 520 bytes. Stack groups are removed even when the result subsequently goes to the same bank. |
| SLICE, DIGITS | Extract fields most-significant bit first. SLICE checks its byte/bit mode, optional ordinal stride and output width. DIGITS takes successive fields of 1–8 bits and emits one byte per field. |
| JOIN_BITS, SUM_ABS | JOIN_BITS concatenates a shifted high value and a checked low field. SUM_ABS accumulates unsigned byte distances from the pivot. Both require the result to fit its requested width. |
| XOR, AND, OR, INVERT, BYTEREV | Apply bit gates to corresponding bytes, zero-extending the shorter binary input at the end. INVERT preserves length. BYTEREV permutes whole bytes. |
| TRUTH, NOT, BOOLAND, BOOLOR, VERIFY | Reduce each byte string to truth with Bitcoin’s negative-zero rule. Return empty or 01 for a boolean result. VERIFY rejects false without writing. |
| ADD, SUB, MUL | Use fixed-width carry arithmetic. ADD and SUB wrap at 64 bits. MUL forms the full 128-bit unsigned product, then writes high before low, observable for shared destinations and stack pushes. |
| NUMEQUAL, LT | Resolve numeric selectors to words, then compare all bits for equality or compare signed two’s-complement values for LT. |

| Banks and control | Base calculation and caller effects |
| --- | --- |
| BREAD, COUNT, DEPTH, PEEK | Model a bank as an ordered live sequence with its declared capacity and width. BREAD resolves the encoded age. PEEK selects bank 0 by numeric depth. COUNT and DEPTH return word counts for the named bank and bank 0 respectively. |
| WRITE, PUSH, TOALT | Append after width checking. WRITE evicts the oldest when full. PUSH and TOALT fail at capacity. TOALT selects bank 1. |
| POP, POPFRONT, FROMALT, TAKE | Remove newest, oldest, newest of bank 1, or a selected depth of bank 0 respectively. Preserve surviving order. TAKE’s tariff includes the intervening slots. |
| IF, REPEAT | Scan both IF arms and branch only on empty or 01. REPEAT visits ordinals zero through last inclusive, then restores the enclosing ordinal. Keep physical scan position separate from expanded signature-site numbering. |
| CALL | Enter an admitted routine with shared machine state and inherited ordinal. Check combined loop and branch depths. Return to the instruction after the call. Base context inlining uses private scratch instead. |
| BATCH | For each visit reset cursor ages, resolve each record’s literal or zigzag-delta cursor operands in order and assign argument registers. Invoke against the live banks. Preserve per-visit, per-record and per-operand charges, and count the entire batch as one main site. |

| Cryptography and transaction operations | Base calculation and caller effects |
| --- | --- |
| HASH, HASH256 | Stream ordered segments through SHA-256 and truncate HASH to its requested width. HASH256 hashes a single scalar and then its full 32-byte digest. Preserve the distinct tariffs. |
| CHAIN, PATH | Use the bounded hash folds below. CHAIN has no stream reads of its own. PATH consumes siblings and possibly the initial node. Charge the public loop tariff before hashing. |
| SIGSITE | Resolve a scalar site or compute HERE from the expanded main layout. SAVE also writes four bytes to its named register. Preserve the selected site across control returns and respect the reserved index limit. |
| SIGHASH | Take the authenticated transaction, prevouts, input index, annex, original leaf and selected site from the outer environment. The serialization and tagged hash can be derived over those bytes. Preserve allowed flags, missing SINGLE output failure and the tariff on cache hits. |
| LOADCURVE | Install a named domain or parse six fixed-width explicit parameters and check their ranges and generator equation. Preserve explicit pricing even when parameters equal a named curve. Unknown named IDs are handled during scan. |
| BIP340SCHNORR | Compose width checks, tagged challenge hashes, modular arithmetic and the specified point operations. Wrong operand lengths reject execution. A well-framed invalid signature returns false. Explicit domains permit composite moduli, so a field-only point library would change semantics. |
| TIMELOCK ABS_HEIGHT, ABS_TIME | Decode a minimal nonnegative Script number of at most five bytes, check locktime units and compare against the transaction locktime. Require a nonfinal input sequence. |
| TIMELOCK REL_BLOCKS, REL_TIME512 | Check unsigned transaction version, sequence disable bit, unit bit and the low 16-bit count. Apply the checks even for a zero amount. |
| Reserved timelocks 1e, 1f | Consume one uninterpreted operand byte and charge dispatch. Continue normally with no other effect. |

[Bank and routine semantics](../register-script.md#bank-instructions-and-operands) ·
[Curve rules and explicit arithmetic](../register-curves.md) ·
[Control evaluator](../lean/RegScript/ReleaseControl.lean)

**Coverage beyond dispatch.** Source selectors can read registers,
constants, an active ordinal or a bank. Numeric selectors impose their
own width rules. Vector stack groups pop from bank 0 and contribute
oldest-to-newest within each group. Destination 15 strictly pushes to
bank 0. These effects belong to operand resolution and result placement,
so replacing MOVE with a free register copy, for example, would lose
observable behavior. Directory declarations, routine ranges and BATCH
records have their own framing. SUCCESS terminates an authenticated main
during scan, including in an unselected arm, and invalidates a routine.
A truncated instruction before the marker still rejects. Ordinary exit
requires an exhausted stream. [Admission and markers](../register-script.md#scan-for-success)

**Companion proposals.** The legacy hash extension assigns SHA1 and
RIPEMD160 their own bounded compression folds and derives HASH160 as
RIPEMD160 of a full SHA-256 digest. All three encodings reject during
scan on the current leaf. WIDEREPEAT would reuse REPEAT execution with
a three-byte body length, a minimum body length of 256 and its specified
entry debit. Its header is a SUCCESS marker on the current leaf.
Historical flat and result-tape leaf versions have different state
models. [Legacy hash extension](../register-script-legacy-hashes.md) ·
[Wide repeat extension](../register-script-widerepeat.md)

## Three definitions worth proving first

| Operation | Context body | Boundary case for the proof |
| --- | --- | --- |
| CHAIN | Given the expanded prefix segments, state and bounds, iterate from start inclusive to end exclusive. Hash the prefix, fixed-width big-endian counter and current state, in that order. Keep the first n digest bytes after **each** round. | Equal bounds return the input state. Segment limits, width checks and the setup debit still apply. |
| PATH | Obtain the initial node from its scalar source or the stream. Apply the optional height-zero leaf hash. For each sibling in stream order, use the current index’s low bit to order the children, shift the index right, then hash the prefix, encoded height, shifted index and ordered children. Truncate at every hash. | At depth zero the optional leaf hash and optional initial stream read still apply. High index bits survive into parent addresses. |
| SHA-256 | Traverse the input segments as one byte sequence. Append the padding bit, zeros and 64-bit big-endian original bit length. For each 512-bit block, decode big-endian words, expand the schedule and execute 64 rounds using rotations, shifts, Boolean functions and addition modulo 2³². Feed the working words back into the chaining state and serialize the final words big-endian. | Lengths 55 and 56 bytes straddle the one-block padding boundary. Empty segments or a segment boundary inside a word must give the same digest as the contiguous message. |

SHA-256 makes the layering concrete. A PATH invocation can expand to
several hash contexts, each to a block loop, each round to word
operations, and each word operation to bit operations. A streaming
definition also avoids requiring a RegScript value large enough to hold
an entire concatenated preimage. These are candidate definitions. Their
register layouts, exact bounds and executable bodies remain to be written.
[Opcode definitions and tariffs](../register-script.md) ·
[Existing hash routine experiments](hash-routines.md)

## What equivalence would establish

Fix a leaf version, an admitted instruction, related caller states, and
host services satisfying the same contracts. For **every** initial budget
and witness stream, replacing the C handler by the expanded context must
give the same verifier outcome. On successful return the caller must see
the same live registers, banks, stream position, signature site and
remaining budget. Include public accounting counters and any failure
observations promised by the verifier API. Private scratch layout and
the number of bit operations are implementation details.

Charge each outer opcode at its specified debit points. A private loop
has a separate termination bound and consumes no extra consensus ticks.
For example, PATH debits its loop before hashing, and uses the parent
message price even for the optional leaf hash. Charging every expanded
instruction as an ordinary dispatched opcode could reject a valid spend
at the exact budget boundary. Operational host errors must also retain
their fatal/error classification under the host contract.
[Hash charges](../register-script.md#work-accounting) ·
[C verifier interface](../interpreter/register_script.h)

The existing Lean lemmas `chain_eq` and `path_eq` relate the modeled C
round loops to the reference folds under their guards and a supplied hash
context. The C proof harnesses separately cover dispatch, operands,
charges and callback behavior. A first new theorem would relate execution
of a concrete RegScript Base CHAIN body to that same reference fold.
Compose the results, then lift the equality through the caller adapter.
Repeat for PATH. Replacing the supplied digest requires another theorem
relating the bit-level body to mathematical SHA-256 and a matching
contract or proof for the C digest provider. The optional accelerated
chain callback has its own contract as well.

Finally, induct on definition rank and on the original verifier’s bounded
execution to substitute proved contexts throughout a spend. Full-verifier
equivalence also depends on the shared admission and host boundaries.
The current proofs give starting lemmas for this construction. The remaining proof target is agreement between the Base bodies and
the release interpreter. Compose that agreement with the existing
source-linked pooled or standalone theorem under its workspace and host
assumptions. The bit-kernel proof covers XOR only.
[Public verifier equivalences](../lean/RegScript/CSourceReleaseVerifier.lean)
[Lean round equivalences](../lean/RegScript/ReleaseHashRounds.lean) ·
[C opcode proof coverage](../interpreter/proofs/README.md)

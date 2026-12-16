# RegScript Base

RegScript Base executes the current declared-bank leaf as a reference
verifier. Give it a transaction, the spent outputs, an input index, the
presented witness and the available ticks. It returns the public receipt.
Base authenticates the committed program and runs its logical register
and bank machine. The C implementation uses physical storage, a byte
walker and optimized handlers for the same spend.
[Run Base locally](../lean/README.md#run-regscript-base) ·
[Public equivalence theorem](../lean/RegScript/BaseModeProof.lean)

## What belongs in Base?

The executable definitions are functions in Lean over words, bytes and
explicit machine effects. This is a shallow embedding: a context is a
typed function, and its private loop is a bounded function iteration.
There is one public wire language. The following decisions keep Base
practical to run and keep implementation choices out of that language.

| Operation useful to the spec author | Where it belongs and why |
| --- | --- |
| Indexed bounded fold with early failure | Private Base operation. CHAIN and PATH instantiate it with different state. The common induction step covers a failed round as well as success. Its iterations have no independent consensus charge. |
| 32-bit rotate, wrapping add, shifts and Boolean operations | Private word operations in the SHA-256 definition. They let the native compiler operate on a word at a time. The spend commits to HASH or an addressed operation. |
| Checked byte-span read and fixed-width encoding | Shared Base helpers. A failed read rejects and a successful read returns a value and the remaining input. This expresses both PATH sibling order and where witness exhaustion is checked. |
| NAND on fixed bit registers | NanoBase proof primitive. It can establish small finite identities such as XOR on every pair of input bits. Materializing bit frames for each SHA round would serve a different execution goal. |

A new wire opcode requires an independent spending use and a tariff.
The operations above already express the reference computations without
assigning another byte of opcode space. For instance, the Base operator
can number hash rounds from the supplied start index, whereas wire
REPEAT also changes the public ordinal and dispatch accounting.
[Base round bodies](../lean/RegScript/BaseRounds.lean) ·
[Executable SHA-256](../lean/RegScript/Hash.lean)

## From Base to bit registers

`regscript_base --nano` starts with the transaction and its physical
witness. It checks the leaf commitment, handles raw and 4HALF programs,
scans and executes the admitted program, and publishes the receipt.
`NanoBase.verify_eq` equates this executable with Base for every input.
The observation includes failure, the final balance, spent and remaining
ticks, dispatches, hash calls and compression blocks.
[Transaction entry](../lean/RegScript/NanoVerifier.lean) ·
[Equivalence to the C-source model](../lean/RegScript/BaseModeProof.lean)

| Part of verification | What runs and what Lean establishes |
| --- | --- |
| Wire and control | The scanner reads frame headers, operand extents, routine directories and BATCH records. A bit-register controller checks nested intervals and early markers on an instruction record tape. Its readout preserves main and routine offsets and reconstructs the release instruction tree. The public evaluator uses that tree, loop ordinals and live cursors. |
| 4HALF transport | A single bit-register program reads compressed bytes and the physical witness budget. It builds the three Huffman tables, copies overlapping back-references, tracks recent distances, and checks the exact output length and final padding. |
| Registers and banks | A single grid holds all 15 registers, bank metadata, live lengths and newest-first slots. Operand selectors read that grid and emit the value and its debit. A write can replace a register or push onto bank zero. Its proof preserves the representation for a subsequent write. Compiled deque operations also cover eviction and removal. |
| Arithmetic and hashing | A bit-vector expression compiles to an acyclic NAND circuit. Signed LT and the 128-bit product from MUL have direct circuit implementations. SHA-256 has a single program for each public message length, including padding and feed-forward. SHA-1 and RIPEMD-160 use checked packed word operations. |
| Authentication and curves | One program authenticates the presented witness against the spent output. It takes the raw path first, runs the 4HALF decoder on a commitment miss, checks the selected header and returns the authenticated program, leaf, stream, control and optional annex. The sighash circuit handles all 256 flag values. A complete Schnorr circuit consumes public key, signature, message and curve bytes. Its proof includes both named curves, explicit domains, square roots, noninvertible coordinates and the final signature decision. |
| Receipt | The entry circuit checks witness geometry, marker bytes and funding. The execution meter carries fuel, dispatches, hash calls and compression blocks between instructions. The terminal circuit emits all 161 bits of the public result from the funded admission word and final counters. Public verification reads acceptance, spending and the four counter lanes from that output. The linker proves each output bit and preservation of caller registers outside the output and scratch regions. |

`RawSpend.program` supplies the complete bit-register program for each
original transaction and witness shape. The selected input supplies the
spent commitment. The scanner discovers definitions and the main program,
the machine allocates the banks from their declarations, and the walker
reads operands and updates the meter on that same frame. Its terminal
observation includes all 161 receipt bits. `RawSpend.spend_program`
identifies the public raw spend with execution of this program.
[Closed program](../lean/RegScript/NanoRawVerifier.lean) · [Wire inputs](../lean/RegScript/NanoRawSpend.lean)

`RawSpend.cSource_eq_of_instructions` goes from the C source model to
the original scalar verifier under the C workspace assumption and one
dispatch hypothesis for the funded program selected by that witness.
The proof derives the original transaction, initial cache and curve,
bank initialization, budget bounds, control flow and receipt. A terminal
scan, including early SUCCESS, has an unconditional Base receipt theorem.
For covered data and transaction operations, the whole-spend theorem
discharges the dispatch obligation through arbitrary IF and REPEAT bodies,
direct calls and BATCH visits. It tracks the shared bank state and meter
across each routine return. HASH and CHAIN are covered. PATH is the last instruction whose
operand handling must still be connected to the whole-spend proof. Once
the prefix, index and initial node are supplied, the PATH proof covers
cursor advancement, metering, leaf and parent hashes, and the root write.
[Mounted PATH execution](../lean/RegScript/NanoMountedPathWork.lean) · The integrated runner has an unconditional all-input receipt theorem.
[Whole-spend program theorem](../lean/RegScript/NanoDataProgram.lean) ·
[Original spend and terminal theorems](../lean/RegScript/NanoOriginalVerify.lean) ·
[Mounted value and arithmetic instructions](../lean/RegScript/NanoMountedAtoms.lean) ·
[All six named-bank operations](../lean/RegScript/NanoNamedBankAtom.lean) ·
[Mounted sighash](../lean/RegScript/NanoMountedSignature.lean) ·
[Terminal receipt circuit](../lean/RegScript/NanoFinalReceipt.lean) ·
[Public receipt equivalence](../lean/RegScript/NanoReceiptOutput.lean) ·
[Witness-to-envelope theorem](../lean/RegScript/NanoPresentedFrame.lean) ·
[Register and bank representation](../lean/RegScript/NanoStoreFrame.lean) ·
[Successive writes](../lean/RegScript/NanoWriteSequence.lean) ·
[4HALF decoder](../lean/RegScript/NanoFourHFrame.lean) ·
[Structural scanner](../lean/RegScript/NanoProgramFrame.lean) ·
[Early-success receipt](../lean/RegScript/NanoEarlyVerify.lean) ·
[Bank program](../lean/RegScript/NanoBankProgram.lean) ·
[SHA-256](../lean/RegScript/NanoShaMessage.lean) ·
[Sighash flags and preimages](../lean/RegScript/NanoAllSighash.lean) ·
[Complete Schnorr verifier](../lean/RegScript/NanoCurveSignature.lean) ·
[Execution meter](../lean/RegScript/NanoExecMeter.lean) ·
[Linked calls](../lean/RegScript/NanoCall.lean) ·
[Authenticated timing comparison](../posts/running-regscript-base.md#how-fast-are-the-executable-paths)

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

## Addressed hashes in the executable model

| Operation | Context body | Boundary case for the proof |
| --- | --- | --- |
| CHAIN | Given the expanded prefix segments, state and bounds, iterate from start inclusive to end exclusive. Hash the prefix, fixed-width big-endian counter and current state, in that order. Keep the first n digest bytes after **each** round. | Equal bounds return the input state. Segment limits, width checks and the setup debit still apply. |
| PATH | Obtain the initial node from its scalar source or the stream. Apply the optional height-zero leaf hash. For each sibling in stream order, use the current index’s low bit to order the children, shift the index right, then hash the prefix, encoded height, shifted index and ordered children. Truncate at every hash. | At depth zero the optional leaf hash and optional initial stream read still apply. High index bits survive into parent addresses. |
| SHA-256 | Traverse the input segments as one byte sequence. Append the padding bit, zeros and 64-bit big-endian original bit length. For each 512-bit block, decode big-endian words, expand the schedule and execute 64 rounds using rotations, shifts, Boolean functions and addition modulo 2³². Feed the working words back into the chaining state and serialize the final words big-endian. | Lengths 55 and 56 bytes straddle the one-block padding boundary. Empty segments or a segment boundary inside a word must give the same digest as the contiguous message. |

Base runs both addressed round contexts over the same private fold.
For SHA-256 the transaction host supplies the Lean word implementation,
including padding and compression. The C embedding can supply a digest
provider and an accelerated chain implementation under the verifier's
host contracts. [Release round dispatch](../lean/RegScript/ReleaseHashRounds.lean) ·
[Transaction context](../lean/RegScript/ReleaseSpend.lean)

## What the proof covers

The round lemmas quantify over the initial value, round count, starting
index and supplied hash context. The PATH lemma also preserves the
remaining input. The outer instruction resolves operands and owns
all debits and counter updates, including PATH's upfront loop debit
and parent-rate pricing of the optional leaf. Replacing the round body
therefore preserves the enclosing operation at an exact budget boundary.

For the complete declared leaf, `BaseMode.verify_eq` equates the public
result of the executable Base entry to the source-linked C verifier
model for the same transaction, selected input, witness and incoming
uint32 pool balance. The result includes rejection or acceptance, balance
and all five receipt counters. The theorem assumes the modeled resident
workspace is available, host services meet their contracts and
finalization succeeds for this runner. The caller supplies the already
admitted balance. Compiled binaries and external crypto libraries have
their own implementation boundaries.
[Entry theorem](../lean/RegScript/BaseModeProof.lean) ·
[Source model and assumptions](../lean/README.md#coverage-of-the-current-release)

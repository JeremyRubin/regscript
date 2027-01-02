# RegScript Base

This study describes the verifier at `65981536`. Its tables retain the
old Boolean Schnorr result and `SIGSITE` semantics. The current leaf
[checks an expected Schnorr verdict](../register-curves.md#signature-verification),
[makes position optional](../register-script.md#why-make-position-optional),
[groups ten binary operations](../register-script.md#grouped-alu),
spells `MOVE` as a one-tick scalar `JOIN`
and [funds each input independently](../register-script.md#work-accounting).

RegScript Base is a reference verifier you can run. Give it a transaction,
the outputs it spends, an input index, the witness, and the available
ticks. It checks the program commitment, runs the instructions, and
returns a receipt with the decision and work counts. This page shows
how Base expresses the opcodes and how Lean checks it against the C
verifier.
[Run Base locally](../lean/README.md#run-regscript-base) ·
[Public equivalence theorem](../lean/RegScript/BaseModeProof.lean)

## What belongs in Base?

Base defines the work of each instruction as a Lean function over
words, bytes, and machine state. It can use a helper to express how an
instruction works, even when that helper has no bytecode of its own.
For example, `CHAIN` and `PATH` can share the same loop function while
keeping their own operands and charges.

| Operation useful to the spec author | Where it belongs and why |
| --- | --- |
| Loop with an index and a bound | `CHAIN` and `PATH` use the same loop with different state. The proof covers success and failure in a round. The opcode’s charge covers its rounds. |
| 32-bit rotations, sums, shifts, and Boolean operations | Base uses these to implement SHA-256. The compiler can run them a word at a time while the spend uses `HASH` or an addressed hash instruction. |
| Bounded reads and fixed-width encodings | A read returns the requested value and the remaining input, or fails if the input is too short. For `PATH` this lets the proof track both sibling order and unread witness bytes. |
| NAND on single-bit registers | NanoBase builds operations from NAND gates. For example, it proves that an XOR circuit gives the expected output for each of the four input pairs. |

A new opcode would need a use in spending programs and its own work
charge. Base can number hash rounds from the supplied start index as
part of an instruction’s definition. A bytecode `REPEAT` also changes
the loop index visible to the program and charges its body instructions.
[Base round bodies](../lean/RegScript/BaseRounds.lean) ·
[Executable SHA-256](../lean/RegScript/Hash.lean)

## From Base to bit registers

`regscript_base --nano` starts with the transaction and its physical
witness. It checks raw authentication first, then tries compact Zstd
on a miss. Nano handles compressed programs through 128 KiB and
rejects scheduled presentations. The [default Base runner](../lean/RegScript/Scheduled.lean)
also checks P2 execution reads. `NanoBase.verifyWith_eq`
equates this evaluator with Base for a shared decoder.
[Resident entry points](../lean/RegScript/Resident.lean) ·
[Proof scope](../lean/README.md#coverage-of-the-current-release)

The observation includes failure, the final balance, spent and remaining
ticks, dispatches, hash calls and compression blocks.
[Transaction entry](../lean/RegScript/Nano/Verifier.lean) ·
[Equivalence to the C-source model](../lean/RegScript/BaseModeProof.lean)

| Part of verification | What runs and what Lean establishes |
| --- | --- |
| Wire and control | The scanner reads frame headers, operand extents, routine directories and BATCH records. A bit-register controller checks nested intervals and early markers on an instruction record tape. Its readout preserves main and routine offsets and reconstructs the release instruction tree. The public evaluator uses that tree, loop ordinals and live cursors. |
| Compact Zstd transport | The Lean verifier decodes the entire resident item. The [decoder proofs](stark/zstd16/README.md#what-lean-proves) relate the C source model to the wire rules on failure, output bytes and the sequence trace used to bound work. |
| Registers and memory regions | A single grid holds all 15 registers, memory region metadata, live lengths and newest-first slots. Ordinary result destinations replace a register or push onto memory region zero. Named operations can read and replace a live slot, append with or without eviction, and remove either endpoint. |
| Arithmetic and hashing | A bit-vector expression compiles to an acyclic NAND circuit. Signed LT and the 128-bit product from MUL have direct circuit implementations. SHA-256 has a single program for each public message length, including padding and feed-forward. SHA-1 and RIPEMD-160 use checked packed word operations. |
| Authentication and curves | One program authenticates the presented witness against the spent output. It takes the raw path first, calls the supplied decoder on a commitment miss, checks the selected header and returns the authenticated program, leaf, stream, control and optional annex. The sighash circuit handles all 256 flag values. A complete Schnorr circuit consumes public key, signature, message and curve bytes. Its proof includes both named curves, explicit domains, square roots, noninvertible coordinates and the final signature decision. |
| Receipt | The entry circuit checks witness geometry, marker bytes and funding. The execution meter carries fuel, dispatches, hash calls and compression blocks between instructions. The terminal circuit emits all 161 bits of the public result from the funded admission word and final counters. Public verification reads acceptance, spending and the four counter lanes from that output. The linker proves each output bit and preservation of caller registers outside the output and scratch regions. |

The active [scalar witness program](../lean/RegScript/Nano/Raw/Active.lean)
uses the public transaction, authenticated paths, item, control, annex,
balance and stream length to specialize a circuit. `--nano-raw` expands
the gates for that stream. [`--nano-packed`](../lean/RegScript/Nano/Raw/Packed.lean)
evaluates the same control program with packed state and has a proof of
the same result. Both modes accept resident compact Zstd.

### Historical shape-only circuit

The earlier circuit targets the [4HALF](stark/4half.md) decoder and
the instruction grammar of `BaseMode.verify`.

`RawSpend.program` supplies the complete bit-register program for each
original transaction and witness shape. The selected input supplies the
spent commitment. The scanner discovers definitions and the main program,
the machine allocates the memory regions from their declarations, and the walker
reads operands and updates the meter on that same frame. Its terminal
observation includes all 161 receipt bits. `RawSpend.spend_program`
identifies the public raw spend with execution of this program.
[Closed program](../lean/RegScript/Nano/Raw/Verifier.lean) · [Wire inputs](../lean/RegScript/Nano/Raw/Spend.lean)

`RawSpend.verify_eq` proves that the raw scalar verifier and Base agree
for every transaction, input index, witness, and starting budget. For
each instruction the scan can reach, Lean checks how both machines read
the operands and update their state. For `PATH`, that includes where the
starting node comes from and what happens if the witness runs out of
siblings. For `CALL` and `BATCH`, the proof tracks the shared memory regions and
budget across the routine. `RawSpend.cSource_eq` gives the same result for
the C source model under its workspace and cleanup assumptions.
[All-input theorems](../lean/RegScript/Nano/Program/Receipt.lean) ·
[PATH instruction](../lean/RegScript/Nano/Path/Atom.lean) ·
[Original spend and terminal theorems](../lean/RegScript/Nano/Original/Verify.lean) ·
[Mounted value and arithmetic instructions](../lean/RegScript/Nano/Mounted/Atoms.lean) ·
[The seven memory operations](../lean/RegScript/Nano/Stack/NamedBankAtom.lean) ·
[Initial array contents](../lean/RegScript/Nano/Fresh/Array.lean) ·
[Mounted sighash](../lean/RegScript/Nano/Mounted/Signature.lean) ·
[Terminal receipt circuit](../lean/RegScript/Nano/Receipt/FinalReceipt.lean) ·
[Public receipt equivalence](../lean/RegScript/Nano/Receipt/ReceiptOutput.lean) ·
[Witness-to-envelope theorem](../lean/RegScript/Nano/Presented/Frame.lean) ·
[Register and memory region representation](../lean/RegScript/Nano/Storage/StoreFrame.lean) ·
[Successive writes](../lean/RegScript/Nano/Storage/WriteSequence.lean) ·
[Historical 4HALF decoder](../lean/RegScript/Nano/FourH/Frame.lean) ·
[Structural scanner](../lean/RegScript/Nano/Program/Frame.lean) ·
[Early-success receipt](../lean/RegScript/Nano/Admission/EarlyVerify.lean) ·
[Memory region program](../lean/RegScript/Nano/Bank/Program.lean) ·
[SHA-256](../lean/RegScript/Nano/Hashing/ShaMessage.lean) ·
[Sighash flags and preimages](../lean/RegScript/Nano/Hashing/AllSighash.lean) ·
[Complete Schnorr verifier](../lean/RegScript/Nano/Curve/Signature.lean) ·
[Execution meter](../lean/RegScript/Nano/Meter/ExecMeter.lean) ·
[Linked calls](../lean/RegScript/Nano/Control/Call.lean) ·
[Authenticated timing comparison](../posts/running-regscript-base.md#how-fast-are-the-executable-paths)

## Operation inventory

Each row describes a group of instructions, the calculation Base uses,
and what the caller observes. The executable definitions show exactly
when an instruction reads each operand and charges its work.
[Ordinary instructions](../lean/RegScript/ReleaseOrdinary.lean) ·
[Policy instructions](../lean/RegScript/ReleasePolicy.lean) ·
[Wire specification](../register-script.md)

| Values and encoding | Base calculation and caller effects |
| --- | --- |
| CONST, MOVE | Copy a bounded value. CONST takes a framed literal from code. MOVE resolves a scalar, which can charge for reading a memory region. Both use ordinary result destinations. |
| READ, ARG | Advance the stream by a checked length. READ takes a nonzero byte count. ARG consumes a shortest-form CompactSize length and permits lengths from zero through 520. |
| LOAD32, LOADCOMPACT | Consume four little-endian bytes or one canonical CompactSize respectively. Return an eight-byte little-endian word, including for zero. |
| PACKCOMPACT | Require a word. Choose the shortest CompactSize tag and emit its little-endian payload when required. |
| PACK, UNPACK | Select minimal signed-magnitude Script number, unsigned little-endian, or unsigned big-endian. Preserve the nine-byte signed minimum, empty zero, unsigned input padding and rejection of invalid formats. |
| SIZE, EQUAL, VERIFY_EQUAL | Encode length as a word, or compare length and all live bytes. EQUAL returns a canonical boolean. VERIFY_EQUAL asserts equality with its scalar or inline literal and has no destination write. |
| JOIN | Resolve vector groups in order and copy the segments in order. Bound the total at 520 bytes. Stack groups are removed even when the result subsequently goes to the same memory region. |
| SLICE, DIGITS | Extract fields most-significant bit first. SLICE checks its byte/bit mode, optional ordinal stride and output width. DIGITS takes successive fields of 1–8 bits and emits one byte per field. |
| JOIN_BITS, SUM_ABS | JOIN_BITS concatenates a shifted high value and a checked low field. SUM_ABS accumulates unsigned byte distances from the pivot. Both require the result to fit its requested width. |
| XOR, AND, OR, INVERT, BYTEREV | Apply bit gates to corresponding bytes, zero-extending the shorter binary input at the end. INVERT preserves length. BYTEREV permutes whole bytes. |
| TRUTH, NOT, BOOLAND, BOOLOR, VERIFY | Reduce each byte string to truth with Bitcoin’s negative-zero rule. Return empty or 01 for a boolean result. VERIFY rejects false without writing. |
| ADD, SUB, MUL | Use fixed-width carry arithmetic. ADD and SUB wrap at 64 bits. MUL forms the full 128-bit unsigned product, then writes high before low, observable for shared destinations and stack pushes. |
| NUMEQUAL, LT | Resolve numeric selectors to words, then compare all bits for equality or compare signed two’s-complement values for LT. |

| Memory regions and control | Base calculation and caller effects |
| --- | --- |
| EMPTY, FILL | Set the width and capacity. EMPTY starts with zero live cells. FILL starts every cell live with fixed-width zero bytes or a variable-width empty value. |
| BREAD, BWRITE, COUNT | Read or replace one live entry by age. A replacement must fit the declared width and preserves count and order. COUNT returns the named memory region’s live count as an eight-byte word. |
| WRITE, PUSH | Append after width checking. At capacity, WRITE evicts the oldest entry and PUSH fails. |
| POP, POPFRONT | Remove the newest or oldest entry of the named memory region. Both require a live entry and preserve the order of the survivors. |
| IF, REPEAT | Scan both IF arms and branch only on empty or 01. REPEAT visits ordinals zero through last inclusive, then restores the enclosing ordinal. Keep physical scan position separate from expanded signature-site numbering. |
| CALL | Enter an admitted routine with shared machine state and inherited ordinal. Check combined loop and branch depths. Return to the instruction after the call. Base context inlining uses private scratch instead. |
| BATCH | For each visit reset cursor ages, resolve each record’s literal or zigzag-delta cursor operands in order and assign argument registers. Invoke against the live memory regions. Preserve per-visit, per-record and per-operand charges, and count the entire batch as one main site. |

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

[Memory region and routine semantics](../register-script.md#memory-instructions-and-operands) ·
[Curve rules and explicit arithmetic](../register-curves.md) ·
[Control evaluator](../lean/RegScript/ReleaseControl.lean)

**Coverage beyond dispatch.** Source selectors can read registers,
constants, an active ordinal or a memory region. Numeric selectors impose their
own width rules. Vector stack groups pop from memory region 0 and contribute
oldest-to-newest within each group. Destination 15 strictly pushes to
memory region 0. These effects belong to operand resolution and result placement,
so replacing MOVE with a free register copy, for example, would lose
observable behavior. Directory declarations, routine ranges and BATCH
records have their own framing. SUCCESS terminates an authenticated main
during scan, including in an unselected arm, and invalidates a routine.
A truncated instruction before the marker still rejects. Ordinary exit
requires an exhausted stream. [Admission and markers](../register-script.md#scan-for-success)

**Companion proposals.** The legacy hash extension assigns SHA1 and
RIPEMD160 their own bounded compression folds and derives HASH160 as
RIPEMD160 of a full SHA-256 digest. All three headers are SUCCESS markers in
the base leaf. WIDEREPEAT would reuse REPEAT execution with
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
uint32 tick balance. The result includes rejection or acceptance, balance
and all five receipt counters. The theorem assumes the modeled resident
workspace is available, host services meet their contracts and
finalization succeeds for this runner. The caller supplies the already
admitted balance. Compiled binaries and external crypto libraries have
their own implementation boundaries.
[Entry theorem](../lean/RegScript/BaseModeProof.lean) ·
[Source model and assumptions](../lean/README.md#coverage-of-the-current-release)

# Comparing the C interpreter with the Lean VM

## Current release

For the `0xda` leaf, both C entry point models agree with the
executable specification on whether a spend passes, the budget it leaves,
and each work counter. The [resident theorem](../../lean/RegScript/BaseModeProof.lean)
uses the [compact Zstd entry proof](../../lean/RegScript/ZstdABI.lean)
to compare the C decoder model with the executable Lean decoder.
Clang supplies the function bodies checked against the reviewed
declarations. The mapping to Lean operations is handwritten.
For scheduled items the [combined proof](../../lean/RegScript/Scheduled.lean)
adds host validation of the VM's execution reads. The C verifier
itself still takes resident bytes.
CI checks `RegScript.Release` with the Lean kernel,
checks the generated curve kernels, and replays the published examples
in both verifiers.
[Proof targets and assumptions](../../lean/README.md#coverage-of-the-current-release) ·
[Reviewing the C to Lean correspondence](../../lean/PROOF_TRUST.md) ·
[Native checks](../README.md#building-and-testing)

Policy kind `0x03` is unassigned and triggers structural SUCCESS.
The historical scalar suite below predates the removal of TRUTH.
The packed leaf treats any nonzero byte as true. The flat leaf keeps
Bitcoin’s negative-zero rule for NOT, VERIFY, BOOLAND and BOOLOR.

The flat-leaf checks compare operands, stack state, and instruction
headers against the earlier interpreter model. They set the machine’s
memory context to null. The wrapper check covers the flat leaf and invalid
Merkle paths. Run these checks from the current repository root.

```sh
for family in operand operand_sequence read write segment_group policy_stack execute_header verify_wrapper
do
    sh "interpreter/proofs/check_${family}.sh" || exit 1
done
```

The historical preflight oracle in `check_scan_header.sh` treats policy kinds
`0x2a..0x2e` as success markers. They now encode word loads and
conversions. The historical `check_policy_scalar.sh` oracle expects
ScriptNum bytes for SIZE and DEPTH. The current leaf's SIZE and COUNT
return eight-byte big-endian words.
Rerun the two historical comparisons at
`e93dc658` to check the instruction set their Lean models describe.
[Historical reproduction and current coverage](../../lean/README.md)


## Historical opcode coverage

The rest of this document describes the full opcode and C-source
comparisons at revision `e93dc658`. Run the commands below from the
repository root of that checkout. The suite uses the pinned Lean toolchain, Python 3, a C11 compiler,
CBMC (including `goto-cc` and `goto-instrument`), and Z3.

```sh
sh interpreter/proofs/run_all.sh
```

For a fast check, run `python3 interpreter/proofs/check_opcodes.py`. It checks
both C opcode enums against the fixture encodings and the symbolic-job roster. At
present 54 programs exercise all 51 defined operations, both IF arms and
all three SIGSITE forms. Each starts with populated registers, both stacks
and an unread witness. For each program the checker runs Lean and C at
every insufficient budget, the exact cost, the cost plus 31 and the
maximum 32-bit balance. It compares rejection or the resulting registers,
stacks, unread witness, site, curve and work. These are concrete executions.

The symbolic jobs below quantify over inputs. Most start at a decoded
handler and give it contracts for its shared routines. For example, a
digest check can allow every possible callback result and observe its input
bytes, and a cell writer can check every byte destined for the same output
register. A watched index is arbitrary. Proving equality at that index
covers the entire logical value.

| Operations | Symbolic comparison |
| --- | --- |
| READ | All counts, cursors, work balances and destinations, including stack allocation and the preserved parts of a resident machine. [READ checks](check_read.sh) |
| SLICE, JOIN_BITS, DIGITS, SUM_ABS, JOIN, VERIFY_EQUAL | Field selection and serialization, segment order, absolute-difference sums, literal and selector equality. The per-handler checks use resolved operands and a destination contract. [Value checks](check_value_ops.sh) |
| HASH, CHAIN, PATH | Prices, ordered hash parts, round addresses, branch ordering, digest truncation and callback results. The fallback CHAIN implementation has an inductive loop proof. The accelerated host chain has a callback contract. [Charges](check_hash_rounds.sh) · [HASH](check_hash_vector.sh) · [CHAIN dispatch](check_chain_dispatch.sh) · [CHAIN rounds](check_hash_chain.sh) · [PATH](check_hash_path.sh) |
| SIGHASH, HASH256 and historical flat-leaf RIPEMD160, SHA1, HASH160 | Callback arguments, selected digest or composition, costs and writes. SIGHASH assumes cached entries correspond to their site and flags. [Digest and cache checks](check_hash_ops.sh) |
| LOADCURVE, BIP340SCHNORR | Lean checks the C handlers with a provider that validates the exact explicit descriptor and returns the specified signature verdict. The raw C curve tag, width and descriptor agree with the selected VM domain. A completed invalid signature writes an empty cell. An operational error aborts. CBMC also checks the calls at the C policy dispatch boundary. [Provider contract](../../lean/RegScript/CSourceCurves.lean) · [Native adapter](../../lean/RegScript/CNativeCurveAdapter.lean) · [Curve checks](check_curve_ops.sh) |
| CONST, ARG | Canonical CompactSize, truncation, payload, cursor, 520-byte cap, work and destination. [Compact value checks](check_policy_compact.sh) |
| EQUAL, TRUTH, NOT, BOOLAND, BOOLOR, VERIFY, MOVE, SIZE, DEPTH | Operand bytes, truth including negative zero, output or rejection, and charges. Equality uses the C library comparison contract. [Scalar checks](check_policy_scalar.sh) |
| XOR, AND, OR, INVERT, BYTEREV | Every byte up to the maximum cell size, zero padding, length, charge and write. Inductive invariants and termination measures check the actual C loops. [Byte checks](check_policy_bytes.sh) |
| ADD, SUB, NUMEQUAL, LT, MUL | Signed-number decoding, both halves of the 64-bit product, both ordered MUL writes, and signed-magnitude serialization. [Arithmetic](check_policy_arithmetic.sh) · [Decoder](check_policy_word.sh) · [Encoder](check_policy_encode.sh) |
| PEEK, TAKE, TOALT, FROMALT | Stack index, charges, live order, allocation and alternate-stack transfer on a resident workspace. TAKE uses the standard memmove contract. [Stack checks](check_policy_stack.sh) |
| ABS_HEIGHT, ABS_TIME, REL_BLOCKS, REL_TIME512 | Raw operands, selectors, dispatch, and all transaction versions, sequence numbers and locktimes. Both sides reject nonminimal, negative and overlong amounts. [Timelock checks](check_timelock.sh) |
| RES1, RES2 | Both decoded instructions with arbitrary argument bytes and balances. [Reserved-op checks](check_policy_reserved.sh) |
| IF, REPEAT | Branch selection, enclosing and selected byte ranges, charges, frame setup and next ordinal. The Lean control-flow theorem composes the decoded control rules over arbitrary bodies. [Frame checks](check_control.sh) · [Control theorem](../../lean/RegScript/ControlRefinement.lean) |
| SIGSITE | All ordinary selectors and site byte widths, cache invalidation, HERE and SAVE with an explicit layout contract. A second check runs the actual layout walk across two nested loops and both branch arms with symbolic counts and active ordinals. See `check_sigsite.sh` and `check_sigsite_layout.sh` at `e93dc658`. |

Shared checks cover every selector encoding, resident destination writes
including overlapping source slices, and the debit routine. The segment checks cover selector expansion, stack release order and both
work charges. Framing checks cover base widths, all 256 policy kind bytes
and CompactSize. A separate check runs the complete C scanner against a
kernel-checked Lean classification for every wire up to two bytes. The span
proof relates a C reader at any valid physical witness cursor to the unread
Lean list. PATH uses the maximum reachable prefix of that list (4,096 bytes)
when checking its digest loop.
[Operands](check_operand.sh) · [Writes](check_write.sh) · [Cursors and spans](check_span.sh) · [Base framing](check_scan_base.sh) · [Policy framing](check_policy_frame.sh) · [Short programs](check_short_wire.sh) · [Segment collection](check_segment_walk.sh) · [Stack groups](check_segment_group.sh)

Consecutive operand reads use one register file and loop ordinal. The Lean
theorem covers any number of selectors from any cursor. It identifies the
successful prefix, its bytes, and the consumed selector count, including a
missing or invalid selector. A source check calls `rs_operand` zero to three
times, covering the consecutive scalar reads through BIP340SCHNORR's public
key, signature and message. Each earlier span retains its original bytes
across subsequent lookups, even when two operands select the same register.
The C check permits arbitrary stack and cache state and uses named cells
at both production inline widths (32 and 520 bytes), provided the selected
register values fit that width. Externally fetched cells and cryptographic
host callbacks require separate contracts.
[Sequence theorem](../../lean/RegScript/COperand.lean) · [Native sequence check](check_operand_sequence.sh)

## What is proved at the handwritten entry point

The two-byte literal certificate runs the real `rs_verify`
on a seven-byte program. READ places two witness bytes in register 0.
VERIFY_EQUAL compares that register with a two-byte literal embedded in
the program. Choose any of the 65,536 literals and any of the 65,536
two-byte witnesses. The certificate checks each pair at both depth zero
and depth one. C accepts exactly the matching pairs, dispatches twice and
spends three units. It leaves 709 at depth zero and 837 at depth one.
On rejection it clears all public result counters. Each envelope has
three items, authentication succeeds, and the resident workspace starts
with zero preallocated stack slots. The allocation contract supplies memory.
[Native harness](literal_receipt.c) · [Lean spend theorem](../../lean/RegScript/CLiteralReceipt.lean)

~~~sh
sh interpreter/proofs/check_literal_receipt.sh
~~~

The command emits the program prefix and control block from Lean and
compiles the public receipt oracle with the pinned Lean toolchain. CBMC
translates the harness, verifier, workspace and opcode sources into one
Boolean verification condition per depth. CaDiCaL produces an UNSAT
certificate for each.
The replay generates ordinary Lean proof terms for the unit propagations
ending in a contradiction. The kernel checks the refutation. This chain
trusts the C frontend, CBMC's translation and library semantics, Lean's
C code generator, the harness, and the conversion of input clauses to the
Lean proposition. The certificate is checked independently of the solver's UNSAT answer.
[Certificate replay](rup_to_lean.py)

Run `sh interpreter/proofs/check_literal_receipt.sh --other-lengths`
for every stream length from zero through 4,000,000 other than two.
CBMC and Z3 check that short reads, leftover bytes and oversize envelopes
all reject at either depth, for arbitrary stream contents and both literal
bytes.

The updated SIGHASH template compares the digest in register 0 with a
32-byte literal. With an authenticated leaf at depth zero or one, an empty
stream and successful allocation, it accepts exactly when the operand
specifies an assigned literal type and the callback returns that literal.
Register sources fail because the registers start empty. The callback
receives the resolved type and position zero with `CODEPOSITION` (the
first instruction), or `UINT32_MAX` without it. Acceptance spends 31
and leaves 793 at depth zero or 921 at depth one.

Lean checks the transaction receipt. Native replay covers all 256 operand
bytes at both depths with matching, mismatching and failed callbacks.
CBMC checks the same receipt at both depths for an arbitrary operand,
literal, digest and callback success bit. The harness saves the scan
span and checks the cursor against it at every instruction boundary.
[C harness](sighash_receipt.c) · [Transaction theorem](../../lean/RegScript/CSighashReceipt.lean)

~~~sh
sh interpreter/proofs/check_sighash_receipt.sh
~~~

### Arbitrary bytecode and the remaining implementation boundary

| Scope | Result |
| --- | --- |
| Every transaction, input index and witness-item list | `Native.verifyEnvelope_eq` gives the acceptance and work receipt of `Host.checkInput` for every path depth, including a one-byte control block. [Public theorem](../../lean/RegScript/NativeReceipt.lean) |
| Every program byte string | `Native.Scan.classify_eq` proves that following absolute cursors and saved ranges yields the reference preflight classification, including malformed encodings and early success. Source checks cover the production header and decreasing scan rank. [Lean scanner](../../lean/RegScript/NativeScan.lean) · [Header](check_scan_header.sh) · [Rank](check_scan_progress.sh) · [Frame restoration](check_walk_resume.sh) |
| Every admitted program within the physical limit, at any initial logical machine | `Native.Execute.run_program` proves agreement on the full successor or rejection across IF, REPEAT and ordinary dispatch. `Native.Execute.evalLeaf_eq` extends this to every wire within the public size limit and any budget. Ordinary instructions use the checked walker step over a logical machine. [Execution theorem](../../lean/RegScript/NativeExecuteCorrect.lean) · [C dispatch](check_execute_header.sh) |
| Every admitted program, site and supplied enclosing ordinals | The physical layout pass recovers the expanded width and each defined site index. The UInt64 implementation gives the exact final width and site on wires within the physical limit. [Layout](../../lean/RegScript/NativeLayout.lean) · [Bounds](../../lean/RegScript/NativeLayoutBounds.lean) |
| Resident workspace across instructions | Allocated IDs and the free chain partition the cells. A write to either stack preserves older values. Group releases preserve retained operand bytes and order. Site selection and SIGHASH lookup preserve agreement of every valid cached digest. [Store](../../lean/RegScript/NativeStore.lean) · [Segments](../../lean/RegScript/NativeSegments.lean) · [Cache](../../lean/RegScript/NativeCache.lean) |
| Public C wrapper across all item lengths | Lean derives witness size and authentication arguments from the C entry point. CBMC compares final publication to the compiled Lean receipt rule under contracts for both walk calls and workspace finish. [Funding](../../lean/RegScript/CSourceFunding.lean) · [Admission](../../lean/RegScript/CSourceAdmission.lean) · [Receipt](../../lean/RegScript/CVerifyResult.lean) · [Wrapper check](check_verify_wrapper.sh) |
| Specific whole-C program families | Empty programs and immediate success markers are checked at every depth from 0 through 128. Further checks cover arbitrary named READ sequences and the ordinal loop. [READ sequences](check_read_walk.sh) · [Marker receipts](check_marker_receipt.sh) · [Ordinal receipt](check_ordinals.sh) |

`Resident.checkWire_program` runs raw bytecode for reads, comparisons,
arithmetic, signature digests, stack movement, and timelocks. It covers
`READ`, `VERIFY_EQUAL`, `SIGHASH`, `ADD`, `SUB`, `NUMEQUAL`, `LT`,
`MUL`, `TOALT`, `FROMALT`, `PEEK`, `TAKE`, `ABS_HEIGHT`, `ABS_TIME`,
`REL_BLOCKS`, and `REL_TIME512`, with `IF` and `REPEAT` nesting within
the wire limits. The compiler reports unsupported instructions separately.

The proof checks the two stacks, registers, free cells, witness position,
work counters, and cached digests after each instruction. It covers a
`MUL` that writes both results to one destination and a `TAKE` that reuses
the source cell. `Resident.compileCode_iff_atoms` identifies the programs
this evaluator can run by checking the instructions in each branch and
loop body. For each admitted program in that set,
`Resident.checkInput_of_eligible` gives the same receipt for every witness
and initial workspace in the model. The two-byte literal and 32-byte
`SIGHASH` examples have proofs of their exact receipts.
[Public theorem](../../lean/RegScript/ResidentReceipt.lean) · [Opcode coverage](../../lean/RegScript/NativeCoverage.lean) · [Raw program theorem](../../lean/RegScript/NativeProgram.lean) · [Template proofs](../../lean/RegScript/NativeSpends.lean) · [Arithmetic](../../lean/RegScript/NativeArithmetic.lean) · [Stack operations](../../lean/RegScript/NativeStack.lean) · [Timelocks](../../lean/RegScript/NativeTimelock.lean)

The Lean build imports Clang declarations from the production C translation
units. Each source proof checks the statements it interprets against the
imported syntax. The build tracks the interpreter source files and their
project headers. Clang preprocessing and printing, the C subset semantics
in the proof modules and the stated ABI and pointer assumptions form the
source-level trust boundary.

`ScanPass.callsWalk` proves termination, the scan tag and preservation of
the VM payload for the imported, ordinary preflight pass on every funded
wire. Its state relation tracks the physical cursor, both nesting counts
and the live prefix of the frame array. The scan can stop at a marker in
either arm of an IF. The separate SIGSITE layout pass uses additional
accumulators and a distinct call mode.
[Physical preflight](../../lean/RegScript/CSourceScanPass.lean) · [Saved frames](../../lean/RegScript/CSourceScanStack.lean)

`RegScript.CSource.ProgramReceipt.verifier_eq` proves equality of the
public receipt functions for every transaction, input index and witness
item list on 32- and 64-bit targets. The source driver and the wire
specification agree on acceptance, spent work and remaining work. Both
control arms, all REPEAT iterations, the SIGSITE layout walk and every
ordinary opcode are covered. Preflight supplies the framing facts needed
by the step simulation, so using the theorem requires no per-script
proof and no additional instruction-count limit.

The theorem uses backed byte spans, a fully resident workspace,
transaction authentication and the corresponding cryptographic services.
It instantiates the digest-chain fallback and successful cleanup. A
separate example shows how a failing external workspace changes the
public receipt. The default Lean tests check the axioms of the universal
theorem.
[Public receipt](../../lean/RegScript/CSourceProgramReceipt.lean) · [Local simulation](../../lean/RegScript/CSourceProgramSimulation.lean) · [Coverage](../../lean/RegScript/CSourceProgramCoverage.lean) · [Cleanup example](../../lean/RegScript/CSourceWorkspaceFinish.lean)

The resident VERIFY_EQUAL proof covers both source-selector and literal
encodings, their work charge, the byte comparison and the updated program
cursor. The curve-pair proof carries a generated small-domain validation
verdict into the physical Schnorr handler and destination write. It assumes
native preparation and signature arithmetic for the chosen valid curve.
[Comparison handler](../../lean/RegScript/CSourceVerifyEqual.lean) · [Physical curve pair](../../lean/RegScript/CNativeResidentCurves.lean)

Per-handler checks use
contracts for shared routines such as operand resolution and writes.
Physical borrowed byte spans, overlapping writes, cache entries and
callback results must retain their specified meanings through composition.
The overflow check proves that moving or growing the pointer table
preserves old cell addresses and bytes, including allocation failures.
For off-device cells, digest and length checks establish exact bytes if
the store retains each value or the fetched bytes avoid a same-length
collision with that value. Receipt equality also requires successful
callbacks, sufficient scratch space and successful finalization.
[Overflow table check](check_overflow.sh) · [Hash-cell contract](../hash_cells.h)

The total Lean VM assumes that the cryptographic and storage services
used by the spend complete as specified. The C API also reports native
operational failures.
[Composition criterion](../../lean/RegScript/Refinement.lean) · [Workspace API](../register_script.h)

## Work-budget debit

`VM.debitRemaining_correct` proves that a scalar oracle returns the same
result as `Machine.debit` for any Lean machine whose work balance is the
represented 32-bit value. It covers every 64-bit charge. A failed debit
returns the sentinel 2³², outside the range of successful balances.
[Lean theorem](../../lean/RegScript/CDebit.lean)

CBMC calls the actual inline `debit` and the C function generated from that
Lean oracle on the same symbolic inputs. The initial spent and remaining
counters can be any 32-bit numbers whose mathematical sum fits in 32 bits.
The historical flat-leaf host starts with zero spent and at most
16,000,656 units remaining. The current host starts each
input with its transaction's remaining ticks, at most 16,000,000.

CBMC checks the return value, exact remaining work, and conservation of
spent plus remaining on success. Both counters retain their values after
failure. An arbitrary byte index checks that all other bytes of the
machine object retain their values on both paths. The helper has no loops.
[C proof harness](debit.c) · [Interpreter implementation](../internal.h)

From the repository root, with the pinned Lean toolchain and CBMC
(tested with 6.8.0), run:

```sh
cd lean
lake build +RegScript.CDebit:c
cbmc --64 --unsigned-overflow-check --unwinding-assertions --drop-unused-functions \
    -I "$(lean --print-prefix)/include" ../interpreter/proofs/debit.c \
    .lake/build/ir/RegScript/CDebit.c
```

This check uses the 64-bit C data model and the installed Lean runtime's
scalar operations. The link from the Lean theorem to the generated C trusts
Lean's code generator. The C result depends on CBMC's semantics and solver.
Opcode cost formulas, scanner behavior and C compiler correctness are
separate proof obligations.

## A complete leaf through `rs_verify`

The seven-byte ordinals script reads one byte on each of two loop
iterations and compares it with the current ordinal. For every byte
stream and VM context, Lean proves that the leaf accepts exactly
`00 01`. With this witness envelope it spends 8 work units and has 832
left. The proof also rules out success-marker exits.
[Lean theorem](../../lean/RegScript/COrdinals.lean)

The checker emits the program, control block, accepted stream and work
constants directly from the Lean definitions. CBMC compares the public
C verifier with that result for every length from 0 to 4,000,000 and
every possible byte of an allocation exactly that long. This covers
all physically admissible stream lengths and the upper boundary where
the complete witness exceeds the size limit. It also checks that failed
executions return zero counters and the workspace reports no error.
[Fixture generator](Ordinals.lean) · [C harness](ordinals.c)

The envelope contains exactly three items with a fixed depth-one
control block and no annex. Its authentication callback succeeds.
The in-memory workspace starts with zero preallocated stack slots.
Heap allocations succeed. This leaf uses no transaction or crypto
callbacks. The comparison covers this interpreter path in CBMC's
64-bit C model. Lean's header emitter, CBMC and Z3 are trusted.

Run the check from the repository root with the pinned Lean toolchain,
a C11 compiler, CBMC and Z3 (tested with CBMC 6.8.0 and Z3 4.15.4).
The native build first checks an accepting witness and a wrong
two-byte witness. CBMC then checks the symbolic input, memory bounds
and unsigned overflow. Unwinding assertions verify that the loop
bound of 12 covers every reachable iteration for this program. The source observer
checks the expected cursor, frame and active ordinal before each real
walker step. Materializing those proved values keeps the solver from
exploring infeasible instruction sequences.

```sh
sh interpreter/proofs/check_ordinals.sh
```

## Native ordinary-instruction dispatch

`CHeader.action_of_op` proves that every successfully framed ordinary
instruction selects the base or policy route. The source check
runs the production `walk_header` at every physical offset inside an
active range, with arbitrary machine data and sufficient counter headroom.
Zero work rejects before the handler. Otherwise the caller charges one
unit, increments dispatches and invokes precisely the selected handler.
Base receives the reader after the header. Policy receives it after
the policy kind. The harness checks dispatch with deques disabled.

The handler contract supplies its boolean result and arbitrary successor
machine and reader. The caller preserves those effects, continues on
success and rejects on failure. Each handler has its own obligation to
consume the correct operand prefix and implement the opcode. The caller
check verifies that it passes the enclosing range and starting cursor.
[Lean route coverage](../../lean/RegScript/CHeader.lean) · [C call-boundary check](execute_header.c)

```sh
sh interpreter/proofs/check_execute_header.sh
```

## Arbitrary sequences of named READ instructions

For a program consisting of any number of two-byte READs to registers
0 through 14, an authenticated register input within the witness
limit accepts exactly when every count is positive and their sum is the
stream length. The byte values and register choices are arbitrary. Each
READ costs one unit. The empty program requires an empty stream and costs
zero. The full witness always supplies the dispatch budget for this family.
[Public spending theorem](../../lean/RegScript/ReadSequence.lean)

The induction follows the production `walk` loop in both passes.

1. `start_walk` installs the original program at cursor zero with zero
   control frames. The wrapper proof checks the initial machine and its
   witness-funded budget. It also checks that the execution pass starts
   after a complete scan, with empty named registers.
2. At any cursor with a complete READ, preflight returns `WALK_MORE` and
   advances by two bytes with the machine unchanged. Execution checks the
   same exported `VM.readFits` guard used in the Lean induction. Success
   advances the program by two, consumes the count from the witness, writes
   those bytes to the named register, and adds one to spent work and
   dispatches. A watched byte proves preservation of the other machine and
   workspace fields and the immutable inputs. A truncated instruction
   rejects. Zero counts, a short stream or exhausted work reject during
   execution.
3. At the end of the program, `walk_step` returns `COMPLETE` with the
   machine unchanged. The wrapper then requires an empty unread stream
   and empty stacks and publishes the receipt on successful finalization.

CBMC checks the actual `start_walk`, `walk_step`, READ implementation,
and in-memory workspace with zero preallocated stack slots, separately
allocated program and witness buffers, and successful allocations. Calls
into unrelated opcode families carry assertions that
must be proved unreachable. Each step covers every valid program and
witness cursor within the physical witness bound. Lean's
`ReadSequence.remaining_eq_leaf` composes the scalar transition over
arbitrary finite lists and proves equality with execution of the raw bytes.
The cross-language induction uses the C driver's repetition of `walk_step`
on `WALK_MORE` and the state-preservation checks above. The C translation
and solver are part of this argument's trusted base.
[Source step check](read_walk.c) · [Wrapper check](verify_wrapper.c)

```sh
sh interpreter/proofs/check_read_walk.sh
```

## Decoded READ

### Named registers

`VM.readRegister_correct` specifies the reference VM's entire step for
each of the 15 named destinations and all 256 count bytes. It covers
every machine state with a representable balance and unread length.
The count must be nonzero, a dispatch unit must remain, and the stream
must contain the requested bytes. The successor contains the exact
prefix in the register, the remaining suffix and one less work unit.
[Lean theorem](../../lean/RegScript/CRead.lean)

CBMC checks the production `debit` and `rs_base_op(OP_READ)` against
the predicate compiled from Lean, with a separate symbolic assertion
for each part of the successful state update. The stream has arbitrary
contents, a length from 0 to 4,000,000, and any valid starting cursor.
The two work counters can take any values whose sum fits in 32 bits.
A symbolic byte index checks all other machine and workspace bytes on
success, and the witness contents on success or rejection. Both models
discard the transient machine on rejection.

The harness starts after decoding the header with one operand byte
available. The heap allocations succeed, the full in-memory workspace
is resident, and the witness is separate from writable cells. The
walker's dispatch telemetry, header decoding and external-cell backends
are separate obligations. Run the check from the repository root.
[C harness](read.c)

```sh
sh interpreter/proofs/check_read.sh
```

### Stack destination

Header `0x0f` pushes the prefix onto the main stack. Both stacks share
the 1,000-cell limit. Lean derives this case from the same READ rule as
the named registers. A separate theorem shows that appending a freshly
allocated or recycled cell ID to the C stack order gives the Lean push
when that ID was free and the other live cells retain their contents.
[Stack theorems](../../lean/RegScript/CReadStack.lean)

The same command checks the stack handler on the fully resident
workspace. It checks successful and rejected inputs across every legal
main/alt stack depth and both allocator paths. On success it checks the
cursor, work balance, main and alt counts, allocated ID, free-list
head, destination length, and every byte of the new top.

Three solver invocations check the same step. The first checks its
result and the new cell. The second checks preservation of the other
machine fields, order entries, cell lengths and workspace configuration.
The third checks every payload byte outside the copied range. Together
these supply the updates and preservation required by `decodeStack_push`
when the input workspace is valid and its free IDs and live IDs are
disjoint.
[Stack harness](read_stack.c)

# Comparing the C interpreter with the Lean VM

## Opcode coverage

Run the cross-interpreter examples and all symbolic checks from the repository
root. The suite uses the pinned Lean toolchain, Python 3, a C11 compiler,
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
| SIGHASH, RIPEMD160, SHA1, HASH256, HASH160 | Callback arguments, selected digest or composition, costs and writes. SIGHASH assumes cached entries correspond to their site and flags. [Digest and cache checks](check_hash_ops.sh) |
| LOADCURVE, BIP340SCHNORR | Named and explicit domains, descriptor shape, costs, signature/message lengths, and the exact host operation and result. Lean’s total signature callback returns a validity bit. C also has a host-error exit. Agreement requires the host to complete each modeled call. [Curve checks](check_curve_ops.sh) |
| CONST, ARG | Canonical CompactSize, truncation, payload, cursor, 520-byte cap, work and destination. [Compact value checks](check_policy_compact.sh) |
| EQUAL, TRUTH, NOT, BOOLAND, BOOLOR, VERIFY, MOVE, SIZE, DEPTH | Operand bytes, truth including negative zero, output or rejection, and charges. Equality uses the C library comparison contract. [Scalar checks](check_policy_scalar.sh) |
| XOR, AND, OR, INVERT, BYTEREV | Every byte up to the maximum cell size, zero padding, length, charge and write. Inductive invariants and termination measures check the actual C loops. [Byte checks](check_policy_bytes.sh) |
| ADD, SUB, NUMEQUAL, LT, MUL | Signed-number decoding, both halves of the 64-bit product, both ordered MUL writes, and signed-magnitude serialization. [Arithmetic](check_policy_arithmetic.sh) · [Decoder](check_policy_word.sh) · [Encoder](check_policy_encode.sh) |
| PEEK, TAKE, TOALT, FROMALT | Stack index, charges, live order, allocation and alternate-stack transfer on a resident workspace. TAKE uses the standard memmove contract. [Stack checks](check_policy_stack.sh) |
| ABS_HEIGHT, ABS_TIME, REL_BLOCKS, REL_TIME512 | Raw operands, selectors, dispatch, and all transaction versions, sequence numbers and locktimes. Both sides reject nonminimal, negative and overlong amounts. [Timelock checks](check_timelock.sh) |
| RES1, RES2 | Both decoded instructions with arbitrary argument bytes and balances. [Reserved-op checks](check_policy_reserved.sh) |
| IF, REPEAT | Branch selection, enclosing and selected byte ranges, charges, frame setup and next ordinal. The Lean control-flow theorem composes the decoded control rules over arbitrary bodies. [Frame checks](check_control.sh) · [Control theorem](../../lean/RegScript/ControlRefinement.lean) |
| SIGSITE | All ordinary selectors and site byte widths, cache invalidation, HERE and SAVE with an explicit layout contract. A second check runs the actual layout walk across two nested loops and both branch arms with symbolic counts and active ordinals. [Site checks](check_sigsite.sh) · [Layout interface](check_sigsite_layout.sh) |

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

### Whole-VM claim

Lean proves equality between its executable byte walker and its tree
evaluator on every wire program, including the result at the public
transaction input. Their range proof covers nested control flow, work
exhaustion and site lookup. They share a logical machine representation
and most primitive opcode implementations. The seven-byte ordinal loop
uses the walker's independent READ and VERIFY_EQUAL implementations.
[Lean validator equality](../../lean/RegScript/WalkerEquivalence.lean) · [Public ordinal receipt](../../lean/RegScript/WalkerOrdinal.lean)

To instantiate `Refinement.evalLeaf_eq` for the handwritten interpreter,
one state relation must connect these checks across successive instructions.
That includes live and free cells, the witness cursor, active control frames,
the sighash cache and the work counters. The raw scanner and iterative walker
must realize the structured Lean execution on arbitrary programs, including
malformed encodings, early success markers and nested signature sites. The
end-to-end ordinal check below discharges those requirements for one leaf.
[Composition theorem](../../lean/RegScript/Refinement.lean)

The C checks use CBMC's 64-bit model, its solver and library semantics, and
Lean's code generator for the exported scalar functions. Resident-memory
proofs assume successful allocations. The telemetry checks assume enough
counter headroom for the reported operation. On rejection the public C
verifier discards the transient working machine. A concrete cryptographic
backend must implement the host contracts to carry the results through that
backend.

## Work-budget debit

`VM.debitRemaining_correct` proves that a scalar oracle returns the same
result as `Machine.debit` for any Lean machine whose work balance is the
represented 32-bit value. It covers every 64-bit charge. A failed debit
returns the sentinel 2³², outside the range of successful balances.
[Lean theorem](../../lean/RegScript/CDebit.lean)

CBMC calls the actual inline `debit` and the C function generated from that
Lean oracle on the same symbolic inputs. The initial spent and remaining
counters can be any 32-bit numbers whose mathematical sum fits in 32 bits.
The host starts with zero spent and at most 4,000,571 units remaining.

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
`00 01`. With this witness envelope it spends 8 work units and has 609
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
bound of 12 covers every reachable iteration for this program.

```sh
sh interpreter/proofs/check_ordinals.sh
```

## Native ordinary-instruction dispatch

`CHeader.action_of_op` proves that every successfully framed ordinary
instruction selects the base, policy or SIGSITE route. The source check
runs the production `walk_header` at every physical offset inside an
active range, with arbitrary machine data and sufficient counter headroom.
Zero work rejects before the handler. Otherwise the caller charges one
unit, increments dispatches and invokes precisely the selected handler.
Base receives the reader after the header. Policy and SIGSITE receive it
after the policy kind. SIGSITE also receives the whole original program,
the absolute header offset and the active ordinal buffer.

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
0 through 14, an authenticated positive-depth input within the witness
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

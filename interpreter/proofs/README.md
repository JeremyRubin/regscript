# Comparing the C interpreter with the Lean VM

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

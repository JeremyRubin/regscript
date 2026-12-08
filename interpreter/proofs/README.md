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

# How Lean checks the RegScript binary

A RegScript verifier returns with **zero ticks left**. Did the spend pass?
It could have used its last tick to succeed. It could also have failed,
because rejection clears the balance. At [revision `fc25c9454`][revision],
the proof follows that distinction down to the return register and the
bytes the RISC-V verifier writes into its caller’s memory.

## Two spends with the same final balance

Take a transaction with one input. The output it spends commits to the
seven program bytes `80 01 00 01 c0 81 2a`. The [directory][directory]
`80 01` contributes one compute unit, worth four ticks.
[`READ r0 1`][read] puts the first witness byte in register `r0`.
[`VERIFY_EQUAL r0 0x2a`][equal] compares it with the literal `2a`.
[One tick][work] pays for the program, two pay for dispatching the
instructions and the last pays for comparing the bytes.

| Witness stream | Verifier returns | Ticks left | Receipt reports |
| --- | --- | ---: | --- |
| `2a` | Accept | 0 | 4 ticks spent, 2 instructions |
| `2b` | Reject | 0 | All fields zero |

The zeroed receipt on failure is a reporting rule. The machine still
had to do the comparison. We ran both inputs through the [Lean
interpreter][spec], the [compiled C verifier][api] and an RV64 emulator
with the node and library calls modeled. All three agreed. How can we
check agreement for **every** program and witness?

## Two ways to read the same instruction

A reviewer compares the [draft rules][draft] with the executable Lean
specification. That takes human judgment. On the implementation side,
a [generator][generator] prints C from typed programs in Lean. Clang
parses the preprocessed C and Lean checks the imported definitions
against the intended operations. Reviewers still have to check the
[handwritten interpretations][trust] of some operations.

![Two paths to the same observable result. Reviewers compare the draft with the Lean specification. A generator emits C from typed programs, Clang reads it back, and Lean checks the imported definitions and compares the source model with the specification.](regscript-source-proof.svg)

The [source proof][source] compares the verdict, updated balance
and all five receipt fields. Suppose `VERIFY_EQUAL` always charged
for the right operand. Our two spends would still pass their tests.
Even comparing nine bytes with one would still reject and clear the
receipt, hiding a charge of one tick where the rules require two.
A [test][mutation] deliberately makes this change and regenerates
matching C. Lean can no longer [prove that the charge uses the
longer length][charge].

## From C to RV64 and back to the same four bytes

The seven program bytes stay in the witness. Clang compiles the
**verifier** that reads them. Our [build script][linker] targets RV64IM
at `-O2`, links the verifier and portable Zstd decoder, and compares the code, read-only
data and addresses with the [recorded image][image].
Take the `!` in [`!memcmp(left.data, right.data, left.len)`][value].
In this build, it becomes one instruction at `0x140f4`. The four bytes
`13 35 15 00` in memory form the [little-endian word `0x00153513`][word].

![Clang and the linker produce the four bytes 13 35 15 00 at address 0x140f4. The Lean loader and Sail decoder agree on sltiu a0, a0, 1. The Sail encoder reproduces the same four bytes.](regscript-rv64-roundtrip.svg)

Lean checks this [round trip][fetch] for **all 9,313 instruction
words**. Our [RV64 loader][loader] and the decoder from [Sail][sail],
a model of a RISC-V processor, must agree on the operation and every
operand. [Sail’s encoder][encode] must then reproduce all 32 original
bits. You can inspect the same instruction with LLVM.

```sh
echo '0x13 0x35 0x15 0x00' |
  llvm-mc -triple=riscv64 -disassemble -show-encoding -M no-aliases
# sltiu a0, a0, 1    # encoding: [0x13,0x35,0x15,0x00]
```

## Who checks `memcmp`?

A running node executes ordinary machine instructions to compare
memory. Our [proof build][linker] links **without a C library**.
The linker assigns `memcmp` the address `0x4000c` and supplies no
instructions there. The [execution proof][comparison] checks the
[call target][compare-code] and both readable byte ranges. It then
continues for every return allowed by the [library contract][memcmp].
To verify the comparison loop itself, we could link a specific
implementation and prove it meets that contract.

![The verified RV64 caller invokes the node’s authentication callback and later calls the C library import memcmp. On return the verified instruction at 0x140f4 converts zero to one for equal bytes.](regscript-host-calls.svg)

The round trip tells us which instruction the bytes encode. A separate
[execution theorem][step] tells us what it does. Back at `0x140f4`,
`sltiu a0, a0, 1` tests whether the unsigned value in the return
register `a0` is less than one. Only zero passes. For `2a` versus
`2a`, `memcmp` returns zero and the verifier turns it into **1**.
For `2b` versus `2a`, any nonzero return becomes **0**. The
[pooled verifier proof][pooled] follows execution through to the
final verdict, balance and receipt.

## What must a node still get right?

The node supplies the [`authenticate` callback][api]. Even perfect
agreement on the verdict would say little about authorization if that
callback approved the wrong program for the output being spent.
The [standalone][standalone] and [pooled][pooled] proofs cover every
opcode in this RV64 build with 520-byte registers, assuming correct
node services, the stated CPU and memory layout, valid buffers and
available storage. For compressed witnesses, [separate proofs][decoder]
cover the decoder. The verifier receives decoded bytes in memory.
A reviewer still needs to check how the node connects the calls and
enforces the [page rules][scheduled].
Other targets, including WebAssembly, need their own evidence.

[Full review guide][trust] · [Reproduce the checks][checks]

[revision]: https://github.com/JeremyRubin/regscript/tree/fc25c9454e051312234bc65aaed1c22f0c9bfdbf
[directory]: ../register-script.md#program-directory
[read]: ../register-script.md#op-read
[equal]: ../register-script.md#op-verify-equal
[work]: ../register-script.md#work-accounting
[spec]: ../lean/RegScript/ReleaseInterpreter.lean
[api]: ../interpreter/register_script.h
[draft]: ../register-script.md
[source]: ../lean/RegScript/CSource/Public/Release.lean
[generator]: ../lean/GenerateC.lean
[trust]: ../lean/PROOF_TRUST.md
[value]: ../interpreter/values.c
[mutation]: ../lean/check_source_changes.py
[charge]: ../lean/RegScript/CSource/Value/Compare.lean
[linker]: ../lean/check_rv64.py
[image]: ../lean/RegScript/RV/Verifier/Image.lean
[sail]: ../lean/sail/README.md#does-sail-decode-the-same-instructions-and-reproduce-the-linked-bytes
[pooled]: ../lean/CheckSailRelease.lean
[word]: https://github.com/JeremyRubin/regscript/blob/fc25c9454e051312234bc65aaed1c22f0c9bfdbf/lean/RegScript/RV/Verifier/Image.lean#L731
[compare-code]: ../lean/sail/VerifierExecVerifyEqualCompare.lean
[loader]: ../lean/RegScript/RV/Verifier/Code.lean
[fetch]: ../lean/sail/VerifierFetch.lean
[encode]: ../lean/sail/SailImages.lean
[comparison]: ../lean/sail/ExecVerifyEqualCompare.lean
[step]: ../lean/sail/SailBridge.lean
[memcmp]: ../lean/sail/Link/Compare.lean
[standalone]: ../lean/CheckSailStandalone.lean
[decoder]: ../lean/sail/README.md#what-do-the-paged-abi-proofs-cover
[scheduled]: ../lean/sail/README.md#what-holds-for-an-arbitrary-serialized-witness
[checks]: ../lean/README.md#checking-the-linked-rv64-helpers

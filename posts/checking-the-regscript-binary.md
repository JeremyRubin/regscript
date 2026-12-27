# How Lean checks the RegScript binary

When RegScript rejects a spend, the pooled verifier must clear the caller’s
tick balance. Suppose you prove that rule in Lean. Why should it still
hold after Clang optimizes the verifier and a RISC-V processor runs it?

The **Lean specification** defines the answer a caller should see.
A separate **Lean program** implements the rules. A printer turns
that program into C. At [revision `fc25c9454`][revision], Lean compares
both the C source model and the execution of the linked RV64 instructions
with the same specification. **The machine proof goes directly back
to the specification.** It doesn’t assume that Clang preserved the
meaning of the C.

<figure class="binary-map" id="proof-map" aria-labelledby="binary-caption">
  <figcaption id="binary-caption">Solid arrows link to proofs. Dashed arrows show how we produce or run the code.</figcaption>
  <div class="binary-start">
    <div class="binary-node"><b>Lean program</b><span>Typed implementation</span></div>
    <span class="binary-print">Print C</span>
    <div class="binary-node"><b>Generated C</b><span>Verifier source files</span></div>
  </div>
  <div class="binary-paths">
    <span class="binary-edge binary-eval"><span>Run a helper in Lean</span></span>
    <div class="binary-return">
      <a class="binary-edge binary-up" href="#recover-the-program-from-c" aria-label="02 Same code after the C round trip"><span><b>02</b> Same code</span></a>
      <span class="binary-edge"><span>Clang parses C</span></span>
    </div>
    <span class="binary-edge"><span>Compile and link</span></span>
    <div class="binary-node"><b>Recovered program</b><span>Clang tree imported into Lean</span></div>
    <div class="binary-node"><b>Linked RV64 image</b><span>9,313 instruction words</span></div>
    <span class="binary-edge"><span>Interpret operations</span></span>
    <a class="binary-edge" href="#check-the-linked-instructions"><span><b>04</b> Check bits and steps</span></a>
    <div class="binary-node"><b>Integer reader</b><span>Value and unread bytes</span></div>
    <div class="binary-node"><b>C source model</b><span>Public verifier in Lean</span></div>
    <div class="binary-node"><b>RV64 execution</b><span>Sail steps and call contracts</span></div>
    <a class="binary-edge" href="#prove-a-helper-correct" aria-label="01 Reader agrees with the Lean specification"><span><b>01</b> Reader agrees</span></a>
    <a class="binary-edge" href="#prove-the-source-result" aria-label="03 Source agrees with the Lean specification"><span><b>03</b> Source agrees</span></a>
    <a class="binary-edge" href="#carry-a-theorem-to-rv64" aria-label="05 RV64 agrees with the Lean specification"><span><b>05</b> RV64 agrees</span></a>
  </div>
  <div class="binary-node binary-spec"><b>Lean specification</b><span>The reader rule and the verifier’s verdict, balance and receipt</span></div>
</figure>

Start at **RV64 execution** and follow [arrow 05](#carry-a-theorem-to-rv64).
Sail models the RISC-V processor. For a caller that meets the
[entry conditions](#what-the-caller-must-supply), Lean constructs a
Sail execution whose return register and memory writes agree with
the specification. We can substitute those machine values into a
theorem about the specified outputs, including the zero balance rule.

## Prove a helper correct

Take a transaction with one input. The output it spends commits to
the seven program bytes `80 01 00 01 c0 81 2a`. The [directory][directory]
starts with `80`, which signals an explicit budget. The verifier has
to read the number `1` from `01` and leave `00 01 c0 81 2a` for the
instruction interpreter.

The [Lean program `uleb32`][reader] describes a loop with shifts,
masks and a stopping condition. The [specification `readU32`][header]
says which integer and remaining bytes to return. Lean can run the loop
itself. [`Header.read_u32_eq`][header] proves that the two agree for
**every byte string**, including truncated and overflowing integers.
The proof uses the recovery equality in arrow 02 to identify the loop
that came back from C.

## Recover the program from C

The [printer][generator] emits the loop as [`rs_uleb32` in `memory.c`][memory].
Clang preprocesses the file and parses the definition. Lean imports
the syntax tree, including Clang’s implicit conversions, and reconstructs
a program in the restricted language. [`Header.uleb_code`][header]
proves that the recovered program equals `uleb32`.

Across the verifier, [`Clang.Release.recovered`][recovery] checks the
normalized programs and their typed trees under one choice of C data
layout. Lean derives the expected trees independently of the printer.
This catches a printer that changes an operand. A mistake in the
original program could survive that round trip, which is why the
behavior proofs matter.

## Prove the source result

One compute unit buys [four ticks][work]. In our example, one tick
pays for entering the program. [`READ r0 1`][read] reads a witness
byte and [`VERIFY_EQUAL r0 0x2a`][equal] compares it with `2a`.
Dispatching those two instructions costs two ticks. The comparison
uses the last one.

| Witness byte | Verdict | Ticks left | Receipt |
| --- | --- | ---: | --- |
| `2a` | Accept | 0 | 4 ticks spent, 2 instructions |
| `2b` | Reject | 0 | All fields zero |

We ran both inputs through the [Lean interpreter][spec], the
[compiled C verifier][api] and an RV64 emulator with the node and
library calls modeled. All three agreed. But imagine charging for
only the right operand of `VERIFY_EQUAL`. Both rows would still pass.
A [mutation test][mutation] makes that change and regenerates matching
C. The [`cost_eq` proof][charge] fails because the rule charges for
the longer operand.

Lean uses `cost_eq` and `equalBytes_eq` in the [instruction proof][ordinary].
At the public entry, [`CSource.Public.imported_pooled`][source] compares
the imported C wrapper and its modeled operations with the
[Lean wrapper][public]. Once the Lean wrapper has unpacked the
input and received a starting balance, it calls [`PooledEntry.pooled`][entry]
with [`ReleaseInterpreter.run`][spec] as the interpreter.

**This is where arrows 03 and 05 meet.** With the same input, ticks
and services, both proofs compare their results to that same Lean
call. The comparison covers the verdict, updated balance and all five
receipt fields when requested. Some operations in the source model
still have [handwritten interpretations][trust] that need review
against the C.

## Check the linked instructions

Clang compiles the **verifier**. The seven program bytes stay in
the witness. The [build check][linker] targets RV64IM at `-O2`,
links the verifier and portable Zstd decoder, and compares code,
read-only data and addresses with the [recorded image][image].

Take the `!` in [`!memcmp(left.data, right.data, left.len)`][value].
It becomes one instruction at `0x140f4`. Follow that instruction
through the two checks behind arrow 04.

| Check | What Lean establishes |
| --- | --- |
| [Decode and re-encode][fetch] | The [RV64 loader][loader] and [Sail][sail] agree that bytes `13 35 15 00` encode `sltiu a0, a0, 1`. [Sail’s encoder][encode] returns the [same 32 bits][word], `0x00153513`. |
| [Execute the instruction][step] | The unsigned comparison with one turns zero in `a0` into **1** and every nonzero value into **0**. |

The first check covers **all 9,313 words**, even code that a particular
spend skips. For execution, [`verifier_runs`][fetch] connects the
steps of the linked instruction model to Sail’s processor state.
The [comparison proof][comparison] checks the [call target][compare-code]
and both readable ranges. It allows every return that satisfies the
[`memcmp` contract][memcmp]. Equal bytes give zero, so `2a` versus
`2a` becomes **1**. Unequal bytes give a nonzero value, so `2b` versus
`2a` becomes **0**. The [opcode proof][opcode] connects the comparison
to the interpreter’s `VERIFY_EQUAL` rule.

You can inspect the same four bytes with LLVM.

```sh
echo '0x13 0x35 0x15 0x00' |
  llvm-mc -triple=riscv64 -disassemble -show-encoding -M no-aliases
# sltiu a0, a0, 1    # encoding: [0x13,0x35,0x15,0x00]
```

## Carry a theorem to RV64

Call the result of `PooledEntry.pooled` above `expected`.
Under the [entry conditions][conditions],
[`PooledPublic.execute`][execution] constructs a connected Sail execution
from `rs_verify_pooled` back to its caller. Here are the equalities it
gives us for that execution.

| Lean specification | What the RV64 caller sees |
| --- | --- |
| `expected.ok` | Return register `a0` holds 1 for true and 0 for false. |
| `expected.balance` | The four bytes at the address passed in `a5` hold this balance in little-endian order. |
| `expected.result` | If the caller supplied a pointer in `a6`, the five 32-bit words there hold the [receipt][receipt]. |

Suppose the caller sees `a0 = 0`. The first row tells us that
`expected.ok` is false. Now apply [`PooledEntry.failure_zero`][failure],
a theorem that mentions no registers or machine instructions. It gives
`expected.balance = 0` and an all-zero `expected.result`. Substitute
those values into the last two rows. **The caller’s balance word and
every requested receipt word are zero.** The reverse inference from
the balance alone would be wrong, as the successful `2a` spend shows.

The [proof of `scheduled_source`][composition] uses this same technique
for a complete serialized witness. Its entire proof body fits on two
lines. The first rewrites the source result to the specification
[`Scheduled.verify`][scheduled-spec] and aligns the decoder models.
The second applies [`scheduled_public`][scheduled-public], which
already relates the RV64 execution to that specification.

```lean
rw [Scheduled.source_eq env available, ZstdTransport.native_eq, ← ZstdTransport.decode_eq]
exact scheduled_public tx idx witness ticks
```

## What the caller must supply

The [pooled][pooled] and [standalone][standalone] theorems cover every
opcode in this build with 520-byte RegScript registers. They require
the stated CPU configuration, calling convention, memory layout,
valid buffers, host services and fresh storage when needed.
The [standalone entry][standalone] reserves its own budget and has
no caller balance pointer. A property of the public result transfers
under these conditions. A claim about timing, every possible hardware
trace or a different binary needs its own proof.

The node supplies [authentication][api]. The proof build also imports
`memcmp` at `0x4000c` without linking a C library. Sail executes the
caller up to that address and resumes under the library contract.
A particular library’s comparison loop remains outside the proof.

For [serialized witnesses][scheduled], failed selection gives the
zero result on the host. A selected input reaches the linked verifier
with decoded bytes in memory. The host supplies decoding and the P2
page check in this theorem. The [decoder proofs][decoder] are separate.
Reviewers still compare the [draft rules][draft] with the Lean
specification and check how a node connects these parts.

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
[public]: ../lean/RegScript/CSourceReleasePublic.lean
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
[reader]: ../lean/RegScript/ReaderPrograms.lean
[header]: ../lean/RegScript/Header.lean
[memory]: ../interpreter/memory.c
[recovery]: ../lean/RegScript/Verifier/Recovery.lean
[ordinary]: ../lean/RegScript/ReleaseOrdinary.lean
[entry]: ../lean/RegScript/PooledEntry.lean
[scheduled-spec]: ../lean/RegScript/Scheduled.lean
[conditions]: ../lean/sail/README.md#how-does-the-pooled-verifier-return
[opcode]: https://github.com/JeremyRubin/regscript/blob/fc25c9454e051312234bc65aaed1c22f0c9bfdbf/lean/CheckSailRelease.lean#L573-L583
[execution]: https://github.com/JeremyRubin/regscript/blob/fc25c9454e051312234bc65aaed1c22f0c9bfdbf/lean/CheckSailRelease.lean#L1577-L1595
[receipt]: https://github.com/JeremyRubin/regscript/blob/fc25c9454e051312234bc65aaed1c22f0c9bfdbf/lean/CheckSailRelease.lean#L858-L862
[failure]: https://github.com/JeremyRubin/regscript/blob/fc25c9454e051312234bc65aaed1c22f0c9bfdbf/lean/RegScript/PooledEntry.lean#L119-L124
[scheduled-public]: https://github.com/JeremyRubin/regscript/blob/fc25c9454e051312234bc65aaed1c22f0c9bfdbf/lean/CheckSailRelease.lean#L1883-L1898
[composition]: https://github.com/JeremyRubin/regscript/blob/fc25c9454e051312234bc65aaed1c22f0c9bfdbf/lean/CheckSailRelease.lean#L1900-L1909

# How Lean checks the RegScript binary

A coin requires a six-block delay and a seven-byte secret. Reveal
`bitcoin` and the spend succeeds on its last tick. Change the first
letter to `c` and the spend fails. **Both leave zero ticks.** How can
we tell which result the compiled verifier will report?

The **Lean specification** defines the spending rules and what the
caller should see. A separate **Lean program** implements the verifier.
A printer turns that program into C. The spending script is input to
the verifier. It stays in the witness.

At [revision `837759d68`][revision], Lean checks the C source model
against the specification. It also checks the linked RV64 instructions
using [Sail][sail], a model of a RISC-V processor.
**The machine proof goes directly back to the same
specification.** It doesn’t assume that Clang preserved the meaning
of the C.

<figure class="binary-map" id="proof-map" aria-labelledby="binary-caption">
  <figcaption id="binary-caption">Solid arrows link to proofs. Dashed arrows show how we produce or run the code.</figcaption>
  <div class="binary-start">
    <div class="binary-node"><b>Lean program</b><span>Typed implementation</span></div>
    <span class="binary-print">Print C</span>
    <div class="binary-node"><b>Generated C</b><span>Verifier source files</span></div>
  </div>
  <div class="binary-paths">
    <span class="binary-edge binary-eval"><span>Model the comparison in Lean</span></span>
    <div class="binary-return">
      <a class="binary-edge binary-up" href="#recover-the-program-from-c" aria-label="02 Same code after the C round trip"><span><b>02</b> Same code</span></a>
      <span class="binary-edge"><span>Clang parses C</span></span>
    </div>
    <span class="binary-edge"><span>Compile and link</span></span>
    <div class="binary-node"><b>Recovered program</b><span>Clang tree imported into Lean</span></div>
    <div class="binary-node"><b>Linked RV64 image</b><span>9,354 instruction words</span></div>
    <span class="binary-edge"><span>Interpret operations</span></span>
    <a class="binary-edge" href="#check-the-linked-instructions"><span><b>04</b> Check bits and steps</span></a>
    <div class="binary-node"><b>Byte comparison</b><span>Equality and tick cost</span></div>
    <div class="binary-node"><b>C source model</b><span>Public verifier in Lean</span></div>
    <div class="binary-node"><b>RV64 execution</b><span>Sail steps and call contracts</span></div>
    <a class="binary-edge" href="#prove-a-helper-correct" aria-label="01 Same rule for equality and cost as in the Lean specification"><span><b>01</b> Same rule</span></a>
    <a class="binary-edge" href="#prove-the-source-result" aria-label="03 Source agrees with the Lean specification"><span><b>03</b> Source agrees</span></a>
    <a class="binary-edge" href="#carry-a-theorem-to-rv64" aria-label="05 RV64 agrees with the Lean specification"><span><b>05</b> RV64 agrees</span></a>
  </div>
  <div class="binary-node binary-spec"><b>Lean specification</b><span>Instruction rules and the verifier’s verdict, balance and receipt</span></div>
</figure>

Follow the last instruction of the [spending script](#prove-a-helper-correct)
down the left column. Then follow the same comparison through C and
the RV64 binary. [Arrow 05](#carry-a-theorem-to-rv64) is where a proof
about rejection in Lean tells us what the caller will find in memory.

## Check a six-block hashlock {#prove-a-helper-correct}

[Run this script in the playground][play]. The version 2 transaction
has one input with `nSequence = 6`. [`CONST`][const] puts the required
delay in `r2`. [`TIMELOCK`][timelock] checks that the input specifies
at least six blocks. The node checks the coin’s actual age.

```text
BUDGET 5CU;
MAIN {
  CONST r2 0x06;
  TIMELOCK REL_BLOCKS r2;
  READ r0 7;
  HASH r1 32 r0;
  VERIFY_EQUAL r1 0x6b88c087247aa2f07ee1c5956b8e1a9f4c7f892a70e324f1bb3d161e05ca107b;
}
```

[`READ`][read] puts seven witness bytes in `r0`. [`HASH`][hash]
puts their 32-byte SHA-256 digest in `r1`. The final instruction,
[`VERIFY_EQUAL`][equal], compares that digest with the one written
into the script. Try changing the first byte under **Witness stream**
from `62` to `63` and running it again.

| Witness text | Digest starts with | Verdict | Ticks left |
| --- | --- | --- | ---: |
| `bitcoin` | `6b88` | Accept | 0 |
| `citcoin` | `71be` | Reject | 0 |

**Can we prove that this particular script accepts?** Yes. The
[companion Lean proof][timed] runs these exact 46 program bytes
through the pooled specification. It assumes successful authentication
and cleanup, starts with 20 ticks and computes SHA-256 in Lean.
It proves both rows, including the full receipts. It also proves
that lowering `nSequence` to five rejects `bitcoin`.

The same file proves a more general fact about [`TIMELOCK`][timelock]
alone. In a version 2 transaction, for every plain block count from
0 through 65,535, this instruction succeeds **if and only if the
count is at least six**. The rest of the script still has to pass.

**What does arrow 01 prove?** The specification asks whether two
byte strings are equal. The implementation checks lengths first,
handles empty strings and compares the bytes. [`equalBytes_eq`][charge]
proves that the modeled comparison gives the specified answer for
**every pair of byte strings**. [`cost_eq`][charge] proves the charge
is one tick per eight bytes of the longer operand, rounded up. Both
spends compare 32 bytes and pay four ticks for the comparison.

## Recover the program from C

Look at the same instruction from the implementation side. The
[Lean program `Value.verifyEqual`][handler] tells the [printer][generator]
how to write [`verify_equal` in `values.c`][value]. Clang preprocesses
the file and parses that C function. Lean [imports the syntax tree][tree],
including implicit conversions, and reconstructs the handler.
[`emitted`][charge] proves that the recovered handler equals the Lean
program we started with.

Across the verifier, [`Clang.Release.recovered`][recovery] checks the
normalized programs and their typed trees under one choice of C data
layout. Lean derives the expected trees independently of the printer.
This catches a printer that changes an operand. A mistake in the
original program could survive that round trip, which is why the
behavior proofs matter.

## Prove the source result

Why do both spends end at zero? [`BUDGET 5CU`][directory] gives this
single input [20 ticks][work]. Entering the 46-byte program costs six
ticks, dispatching five instructions costs five, loading the constant
costs one and hashing costs four. The final comparison spends the
last four. Success reports **20 ticks spent and five instructions**.
Failure clears the balance and every field of the receipt.

These two tests would miss a verifier that always charged for the
right operand. Both operands have the same length. A [mutation
test][mutation] makes that mistake in the Lean implementation and
regenerates matching C. The round trip still works, but Lean can no
longer prove `measured_eq`, the lemma that `cost_eq` uses to pick the
longer length.

The [instruction model][model] puts the two comparisons side by side.
The [instruction proof][ordinary] uses both results from arrow 01 to
replace the modeled operations with the specification’s rules.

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

Clang compiles the **verifier**. The [build check][linker] targets RV64IM at `-O2`,
links the verifier, portable Zstd decoder and [four memory routines][library],
and compares code,
read-only data and addresses with the [recorded image][image].

Take the `!` in [`!memcmp(left.data, right.data, left.len)`][value].
It becomes one instruction at `0x140f4`. Follow that instruction
through the two checks behind arrow 04.

| Check | What Lean establishes |
| --- | --- |
| [Decode and re-encode][fetch] | The [RV64 loader][loader] and [Sail][sail] agree that bytes `13 35 15 00` encode `sltiu a0, a0, 1`. [Sail’s encoder][encode] returns the [same 32 bits][word], `0x00153513`. |
| [Execute the instruction][step] | The unsigned comparison with one turns zero in `a0` into **1** and every nonzero value into **0**. |

The first check covers **all 9,354 words**, even code that a spend
skips. The verifier and decoder contribute 9,313 words and the
[memory routines][library-fetch] add 41. For execution, [`verifier_runs`][fetch]
connects the linked instruction model to Sail’s processor state.

The [caller proof][comparison] checks both readable ranges and the
[call target][compare-code]. At `0x4000c` a jump takes us to
`0x40084`. The [loop proof][memcmp] follows the two unsigned byte
loads and the branch. Each matching pair advances both pointers.
The [caller resumes][join] with the registers and memory left by
the loop.

For `bitcoin`, all 32 bytes match. The loop returns zero and
`sltiu` produces **1**. For `citcoin`, the first bytes differ.
The loop returns `0x71 − 0x6b = 6` and `sltiu` produces **0**.
The [opcode proof][opcode] connects the comparison to the
interpreter’s `VERIFY_EQUAL` rule.

Changing the first load from unsigned (`lbu`) to signed (`lb`) in
a copy of the linked words broke the [load proof][memcmp].
Both example verdicts would still be correct, but comparing `ff`
with `00` would give −1 instead of 255.

You can inspect the same four bytes with LLVM.

```sh
echo '0x13 0x35 0x15 0x00' |
  llvm-mc -triple=riscv64 -disassemble -show-encoding -M no-aliases
# sltiu a0, a0, 1    # encoding: [0x13,0x35,0x15,0x00]
```

## Carry a theorem to RV64

Call the result of `PooledEntry.pooled` above `expected`.
Take any input and starting state satisfying the [entry conditions][conditions].
For either authentication result, [`PooledPublic.execute`][execution]
constructs a Sail execution from `rs_verify_pooled` back to its caller.
It chooses successful allocation and cleanup if needed. The theorem
establishes these equalities for that execution.

| Lean specification | What the RV64 caller sees |
| --- | --- |
| `expected.ok` | Return register `a0` holds 1 for true and 0 for false. |
| `expected.balance` | The four bytes at the address passed in `a5` hold this balance in little-endian order. |
| `expected.result` | If the caller supplied a pointer in `a6`, the five 32-bit words there hold the [receipt][receipt]. |

Now substitute the [three script theorems][timed] into the first
row. For `bitcoin`, `too_early` gives `a0 = 0` at five and `at_six`
gives `a0 = 1` at six. For `citcoin`, `wrong_secret` gives `a0 = 0`
at six. We can prove a new script’s verdict in Lean and reuse
the same RV64 theorem.

Suppose the caller sees `a0 = 0`. The first row tells us that
`expected.ok` is false. Now apply [`PooledEntry.failure_zero`][failure],
a theorem that mentions no registers or machine instructions. It gives
`expected.balance = 0` and an all-zero `expected.result`. Substitute
those values into the last two rows. **The caller’s balance word and
every requested receipt word are zero.** The reverse inference from
the balance alone would be wrong, as the successful `bitcoin` spend shows.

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

**What does checking both ways buy us?** Each proof gives us a
separate route to the same answer. For the same selected input,
starting balance and service replies, we get a cross-check by
substitution, exactly as in `scheduled_source`.

**Modeled C result = Lean specification result = modeled RV64 result**

That equality covers the verdict, balance and requested receipt.
For instance, the C model and the modeled RV64 execution can’t
both satisfy the proofs and disagree about accepting `bitcoin`.

## What the caller must supply

The [pooled][pooled] and [standalone][standalone] theorems cover every
opcode in this build with 520-byte RegScript registers. They require
the stated CPU configuration, calling convention, memory layout,
valid buffers, host services and fresh storage when needed.
The [standalone entry][standalone] reserves its own budget and has
no caller balance pointer.

The node supplies [authentication][api]. The proof relies on the
[hash service][digest] to return the correct digest. It checks how
the verifier uses that result. The linked RV64 proof covers its
own memory routines. A build that substitutes a platform C library
still relies on that library.

For [serialized witnesses][scheduled], failed selection gives the
zero result on the host. A selected input reaches the linked verifier
with decoded bytes in memory. The host supplies decoding and the P2
page check in this theorem. The [decoder proofs][decoder] are separate.

## What remains in the trusted computing base?

**Lean checks the proofs. The node runs the verifier.** We check
the generated C into the repository so anyone can read functions
like [`verify_equal`][value] and [build the verifier][build-c] with
a C toolchain alone. The executable has no Lean dependency.

Lean belongs to the trusted computing base (TCB) of the correctness
claim. If a bug in Lean’s kernel let an invalid proof pass, we could
lose the guarantee even if the C code were perfectly correct.

**Checking the proofs.** Both routes use the same Lean kernel.
The [Sail execution audit][audit] allows three standard
Lean axioms (`propext`, `Classical.choice` and `Quot.sound`) and one
Sail platform flag. The proofs work for either value of the flag.

**Connecting the C files to Lean.** The source check relies on
preprocessing, Clang’s parser, the [conversion of its output][frontend]
into Lean trees and the handwritten interpretations of C operations.
It can establish the expected behavior of the source model without
using Sail.

**Interpreting the RV64 bytes.** The machine proof relies on the
[translation of Sail into Lean][machine-trust], the choice of instruction
handlers, their connection to flat memory and the handwritten loop
that fetches and steps through instructions. It checks the linked
bytes directly, without assuming the C round trip was sound.

**The proofs reinforce each other because they expose different
mistakes.** Take the final comparison in our hashlock. Change one
thing at a time.

| Hypothetical mistake | What would we see? |
| --- | --- |
| Our C model treats differing bytes as equal. | [`equalBytes_eq`][charge] fails. We can still check the verdict directly from the RV64 bytes. |
| Clang reverses `!memcmp` during optimization. | The C proof still predicts acceptance for `bitcoin`. The [build check][linker] flags the new bytes. Even if we record them, the execution proof fails. |
| Sail reverses the comparison in `sltiu`. | The [instruction proof][sltiu] fails even with the correct bytes. We can compare the Sail rule with the instruction and the C expression. |

A disagreement helps us find a mistake. Agreement on the result
doesn’t certify either toolchain. Both models could still agree
on the wrong answer.

## How could RegScript still have bugs?

**We could ask the wrong question.** Suppose a wallet promises a
six-block delay but writes `CONST r2 0x07`. Both verifier proofs
still hold. At six the verifier correctly rejects the spend, and
the wallet has broken its promise.

This is why the statement of [`at_six`][timed] matters. It requires
acceptance at six independently of the delay encoded in the script.
Change just the `0x06` in `program` to `0x07` and that proof fails.
The proofs of rejection at five and with the wrong secret still pass.
To try it, run `lake build RegScript.TimedHashlock` from `lean/`.

The same distinction applies to consensus. Reviewers must compare
the Lean rules and the properties we chose to prove with the
[draft BIP][draft]. Both verifier proofs share those rules.

**The running node could differ from the model.** The code, constants
and addresses must match the checked image. A different build, such
as the playground’s WebAssembly, needs its own check. Even with the
same bytes, the CPU must behave as modeled. The theorem gives a
returning execution for each allowed input. It leaves hardware
instruction fetch, traps and virtual memory outside the model.

**A correct verdict can still cost too much.** The proof accounts
for the 20 ticks in our example. It gives no upper bound on the time
a node takes to spend them. Pricing still needs benchmarks.

The two proofs give us strong evidence that **the checked binary
implements the Lean rules** under the stated conditions. Deciding
whether those are the rules Bitcoin should enforce still takes review.

[Full review guide][trust] · [Reproduce the checks][checks]

[revision]: https://github.com/JeremyRubin/regscript/tree/837759d688272227ef7ee2c3b8d05e4875ecf923
[directory]: ../register-script.md#program-directory
[const]: ../register-script.md#op-const
[read]: ../register-script.md#op-read
[equal]: ../register-script.md#op-verify-equal
[work]: ../register-script.md#work-accounting
[spec]: ../lean/RegScript/ReleaseInterpreter.lean
[api]: ../interpreter/register_script.h
[build-c]: ../interpreter/Makefile
[audit]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/sail/Execution/Audit.lean#L9-L16
[frontend]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/PROOF_TRUST.md#L1779-L1784
[machine-trust]: ../lean/sail/README.md#trust-boundary
[sltiu]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/sail/SailBridge.lean#L248-L252
[timed]: ../lean/RegScript/TimedHashlock.lean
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
[word]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/RegScript/RV/Verifier/Image.lean#L731
[compare-code]: ../lean/sail/VerifierExecVerifyEqualCompare.lean
[loader]: ../lean/RegScript/RV/Verifier/Code.lean
[fetch]: ../lean/sail/VerifierFetch.lean
[encode]: ../lean/sail/SailImages.lean
[comparison]: ../lean/sail/ExecVerifyEqualCompare.lean
[step]: ../lean/sail/SailBridge.lean
[library]: ../interpreter/rv64/memory.S
[library-fetch]: ../lean/sail/Libc/Fetch.lean
[memcmp]: ../lean/sail/Libc/Compare.lean
[join]: ../lean/sail/Libc/Execute.lean
[standalone]: ../lean/CheckSailStandalone.lean
[decoder]: ../lean/sail/README.md#what-do-the-paged-abi-proofs-cover
[scheduled]: ../lean/sail/README.md#what-holds-for-an-arbitrary-serialized-witness
[checks]: ../lean/README.md#checking-the-linked-rv64-helpers
[play]: ../web/playground.html?example=timed-hashlock
[timelock]: ../register-script.md#timelocks
[hash]: ../register-script.md#op-hash
[handler]: ../lean/RegScript/Verifier/Programs/Value.lean
[tree]: ../lean/RegScript/Verifier/Source/Value.lean
[model]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/RegScript/ReleaseOrdinary.lean#L109-L118
[digest]: ../lean/sail/Link/Digest.lean
[recovery]: ../lean/RegScript/Verifier/Recovery.lean
[ordinary]: ../lean/RegScript/ReleaseOrdinary.lean
[entry]: ../lean/RegScript/PooledEntry.lean
[scheduled-spec]: ../lean/RegScript/Scheduled.lean
[conditions]: ../lean/sail/README.md#how-does-the-pooled-verifier-return
[opcode]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/CheckSailRelease.lean#L573-L583
[execution]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/CheckSailRelease.lean#L1577-L1595
[receipt]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/CheckSailRelease.lean#L858-L862
[failure]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/RegScript/PooledEntry.lean#L119-L124
[scheduled-public]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/CheckSailRelease.lean#L1883-L1898
[composition]: https://github.com/JeremyRubin/regscript/blob/837759d688272227ef7ee2c3b8d05e4875ecf923/lean/CheckSailRelease.lean#L1900-L1909

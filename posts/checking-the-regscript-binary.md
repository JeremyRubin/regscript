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

We ran both inputs through the [Lean interpreter][spec] and the
[compiled C verifier][api]. They agreed. The zeroed receipt on failure
is a reporting rule. The machine still had to do the comparison.
Those tests cover two inputs. How can we check agreement for
**every** program and witness?

## Two ways to read the same instruction

A reviewer starts by comparing the [draft rules][draft] with the
executable specification written in Lean. This step takes human judgment.
The specification gives a precise answer to compare against. For a
verifier drawing from a shared transaction budget, the [source proof][source]
compares the verdict, the updated balance and all five fields of the
optional receipt. These count ticks spent and remaining, instructions
dispatched, hash calls and hash compression blocks.

![Two paths to the same observable result. Reviewers compare the draft with the Lean specification. A generator emits C from typed programs, Clang reads it back, and Lean checks the imported definitions and compares the source model with the specification.](regscript-source-proof.svg)

On the implementation side, a [generator][generator] prints ordinary C
from typed programs in Lean. Clang parses that C after preprocessing.
Lean checks the imported definitions against the intended operations.
For [`VERIFY_EQUAL`][equal], it can tell which length the
[generated C][value] chooses on each arm of a conditional. Some
operations still have [handwritten interpretations][trust]. A reviewer
has to check that those interpretations capture what the C does.

Suppose the implementation always charges for the right operand. Our
two spends would still pass their tests. Even comparing nine bytes
with one would still reject and clear the receipt, hiding a charge of
one tick where the rules require two. A [test][mutation] deliberately
introduces the wrong choice and regenerates matching C. The C still
matches the generator, but Lean can no longer [prove that the charge
uses the longer length][charge].

## What actually runs on the processor?

A compiler bug could survive every source check. A [build script][linker]
recompiles and links the portable verifier and compact decoder, then
compares the instructions, read-only data and addresses with the
[recorded image][image]. For all 9,313 instruction words, Lean checks
that [Sail][sail], a model of a RISC-V processor, decodes the expected
instruction and encodes it back to the original bits. That ties the
claim to one binary. Other targets, including the browser’s WebAssembly
build, need their own evidence.

![The linked verifier asks the host to authenticate the program, compares the two bytes through a host call, and returns a verdict and receipt. Sail covers the verifier instructions between external calls.](regscript-host-calls.svg)

The [pooled entry proof][pooled] then constructs a Sail execution from
function entry back to the caller that produces the result predicted
by the Lean specification. Follow [the comparison][comparison] in our
example. The verifier passes pointers to two readable bytes to
`memcmp`. The [contract][memcmp]
requires a zero result exactly when those bytes match. The verifier
then puts **one** in the return register `a0` for acceptance, or
**zero** for rejection. Lean checks that reversal and the writes to
the balance and receipt. The host supplies the comparison routine.

## What must a node still get right?

The [standalone][standalone] and [pooled][pooled] proofs cover every
opcode with the release service table and 520-byte registers. They
assume the stated processor and memory layout, valid buffers and
available storage when the verifier requests it. The host must
authenticate the program against the actual spent output and implement
services such as transaction hashing correctly. Even perfect agreement
on the return value would say little about authorization if the host
approved the wrong program.

For compressed witnesses, [separate machine proofs][decoder] cover the
four decoder entry points. The [scheduled comparison][scheduled]
models the host selecting the program and checking that pages needed
during execution remain available. The linked verifier receives the
decoded program in memory. A node reviewer still needs to check how
the host connects those calls and enforces the page rules.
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
[comparison]: ../lean/sail/WalkExecAllVerifyEqual.lean
[memcmp]: ../lean/sail/Link/Compare.lean
[standalone]: ../lean/CheckSailStandalone.lean
[decoder]: ../lean/sail/README.md#what-do-the-paged-abi-proofs-cover
[scheduled]: ../lean/sail/README.md#what-holds-for-an-arbitrary-serialized-witness
[checks]: ../lean/README.md#checking-the-linked-rv64-helpers

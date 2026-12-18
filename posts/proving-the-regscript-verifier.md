# What Lean proves about the RegScript verifier

A wallet can prove a spending rule against the RegScript specification
and carry that proof over to the C verifier model. For a public-key
hash lock, Lean proves that every accepted spend must reveal a matching
key and supply its signature on the transaction digest. The proof works
for every 20-byte key hash the wallet might use.
[Signed template walkthrough][wallet]

That step rests on a theorem at revision `e93dc658`. For every program
and witness, the C model and the specification agree on whether the
spend passes, how much work it uses, and how much work remains. This
includes malformed witnesses and spends that exhaust their budgets.
Applying the theorem to deployed code also requires the compiler,
workspace, and host assumptions below.
[Universal theorem at that revision][theorem]

The current instruction set has a separate proof covering the verifier’s
full result. For compact Zstd, the C source model agrees with the
wire decoder on failure, output bytes and the sequence trace. Lean
checks all decoder function bodies through Clang. The mapping from
those bodies to Lean operations is handwritten.
[Current proof scope and historical build](../lean/README.md)

## What counts as the same answer?

In this revision, the simplest witness is `[stream, program, [0xe9]]`.
The program reads its input from `stream`. The last item is the control
block. Here the output commits directly to the program’s leaf, so the
control block needs only the `0xe9` byte. A longer path includes sibling
hashes in the control block. The witness can also end with an optional
annex that starts with `0x50`. [Witness layout][entry] · [Lean constructor][leaf-witness]

`ProgramReceipt.verifier_eq` covers every modeled transaction, every
32-bit input index, and every list of witness items. Omit the program
item or change a byte so it fails to match the output’s commitment and
both verifiers reject. The proof covers authentication as well as what
happens after the interpreter starts. [Public verifier][theorem] · [Bytecode scan][preflight]

The equation below compares the C entry point with the specification.
Both report three values, called the receipt. The work budget starts at
656 units and adds four for each byte in the serialized witness.

```lean
ProgramReceipt.verifyInput resources scratch bits tx idx items =
  Receipt.ofLeaf (Host.workBudget (Host.witnessSize items)) (Host.checkInput tx idx items)
```

| Outcome | Accepted | Work spent | Work remaining |
| --- | --- | ---: | ---: |
| Rejection, even after work has been done | No | 0 | 0 |
| The initial scan finds a success marker | Yes | 0 | Full budget |
| Normal return with R units left | Yes | Budget − R | R |

The C interface reports three additional counters for profiling
(dispatches, hash calls and hash blocks). The theorem compares the three receipt fields in the table. [Receipt definition][receipt] · [C interface][api]

## A byte that exercises both stacks and a signing site

One test program reads a byte and runs a loop four times. Each time around,
it pushes the byte onto one stack, pops it onto the other, and takes it into
register 1. It also saves its current *signing site* in register 2. This is
a position in the program that can be included in a transaction signature
digest.
[Example program][demo] · [Signing-site rules][draft]

Inside the loop is an `IF` whose other arm never runs. Its instruction
still occupies a signing site. The initial `READ` takes site 0, and each
trip around the loop accounts for six sites. The four saves therefore
record 5, 11, 17 and **23**. Counting only the instructions in the chosen
arm would give the wrong final number.

The program checks that register 2 holds 23 and register 1 holds `0x78`.
Give it `0x78`. It executes 24 instructions, uses 61 of its 832 units,
and succeeds with 771 left. Give it `0x79` and the last comparison fails.
The returned receipt reports zero for both work counters. Lean proves
both results, and a test checks them against the compiled C verifier.
[Lean proof][demo] · [Native test][native-test]

## How the proof gets past one instruction

Consider the loop’s `TAKE` instruction. In the specification, it removes
an item from a list and writes its bytes to a destination. In C, it borrows
a pointer to a cell, shifts the stack indices and releases the cell.
The destination can immediately reuse it. Could `TAKE` overwrite the very
bytes it is about to copy?

Lean checks that releasing the cell changes its length field while the
bytes remain available for the write. The C interpreter finishes the
instruction with the same stack contents and work balance as the
specification. This is how the proof moves through a program. Start the
two machines in the same state and they either fail together or agree
again after the next instruction.
[Physical `TAKE` proof][take] · [Instruction proofs][simulation]

The initial scan finds the instruction boundaries in both arms of every
`IF`. A loop proof shows that every program admitted for execution
eventually returns. The protocol’s limits on size, nesting and work
apply. The proof adds no instruction-count cutoff.
[Scan coverage][coverage] · [Loop theorem][theorem]

## What has to be true outside Lean?

**C source and compiler.** Lean uses Clang to read selected definitions
from the C source after preprocessing. For example, it checks that the
helper for rounding up a work charge returns `(n + width - 1) / width`.
Change the `1` to `2` and the check fails. A second proof checks the
charge at width 8 for every permitted value length using the same
fixed-width arithmetic as C. Applying the result to a binary assumes
that Clang reports the source faithfully, the model matches C, and the
compiler and linker preserve the behavior. The Lean specification must
also express the intended draft rules.
[Source importer][frontend] · [Rounding proof][charge]

**Caller and storage.** The caller supplies separate witness items that
stay fixed during execution. The workspace uses valid, separate buffers
on a machine with a 32- or 64-bit `size_t`. It backs 1,015 cells with 520
bytes each for 15 registers and 1,000 shared stack slots. Cleanup must
succeed. One example uses 7 units and leaves 949. If external storage
cleanup fails, that example rejects with zero counters.
[Workspace contract][resident] · [Cleanup example][cleanup]

**Host and cryptography.** The host must supply the correct spent output,
transaction fields, leaf and annex, with hash and curve functions that
match the specification. Lean checks which key, signature, message and
curve reach the Schnorr verifier. The theorem uses the digest fallback for
`CHAIN`. Separate proofs cover the native curve and OpenSSL chain adapters
under their backend contracts. A wallet that relies on signatures being
unforgeable makes a further cryptographic assumption. [Transaction functions][crypto] · [Curve adapter][curves] · [CHAIN adapter][chain]

## What a wallet can do with this

Once you have proved how the example runs in the specification, two more
lines give the result for the C model.

```lean
rw [verifier_eq r scratch bits abi resident]
exact transaction tx idx input present commitment matched
```

The first line replaces the C model’s result with the specification’s
result. The second applies the proof for this transaction. A wallet author
can use the same first line for a different program, then supply a proof
of the spending rule that matters to that wallet. Verifier agreement alone
cannot catch a mistake both machines faithfully execute, such as an
unintended path that spends without a signature.
[Complete example][demo] · [Wallet safety contract][safety]

To check the universal theorem locally, start at the repository root
with the pinned Lean toolchain and a C11 Clang installed.

```sh
mkdir -p build/proof-e93dc658
git archive e93dc658776461b385918cf1ee5e535a7bd10746 | tar -x -C build/proof-e93dc658
cd build/proof-e93dc658/lean
lake build RegScript.CSourceProgramReceipt RegScript.Tests
lake env leanchecker --fresh RegScript.CSourceProgramReceipt
```

The build also checks the theorem’s axiom report. It lists the three
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
[Build guide][guide] · [Axiom checks][checks]

[theorem]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramReceipt.lean
[entry]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/register-script.md#entry-and-exit
[leaf-witness]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/HostLeaf.lean
[native-test]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/interpreter/conformance.py
[receipt]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/NativeReceipt.lean
[api]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/interpreter/register_script.h
[preflight]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceScanPass.lean
[take]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourcePolicyStackAt.lean
[coverage]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramCoverage.lean
[simulation]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramSimulation.lean
[demo]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramReceiptDemo.lean
[draft]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/register-script.md#transaction-signatures
[resident]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceDest.lean
[cleanup]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceWorkspaceFinish.lean
[crypto]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/Concrete.lean
[curves]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CNativeCurveAdapter.lean
[chain]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CNativeHashChain.lean
[frontend]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceFrontend.lean
[charge]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceCharge.lean
[wallet]: ../web/proving-safety.html#certificate
[safety]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/MiniscriptSafety.lean
[guide]: https://github.com/JeremyRubin/regscript/blob/main/lean/README.md
[checks]: https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/Tests.lean

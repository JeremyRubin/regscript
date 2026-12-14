# What Lean proves about the RegScript verifier

The source theorem in this article covers revision `e93dc658`. The
fixed-word and routine ISA has separate word-encoding theorems and native
conformance tests. Extending the complete verifier theorem to that ISA
remains open. [Current proof scope and historical build](../lean/README.md)

Suppose you’re writing a wallet that locks a coin to a public-key hash.
You want to know that anyone who spends it must supply a matching key
and sign the transaction. In Lean you can prove that rule once for every
20-byte key hash the wallet will use. The question for a wallet author
is whether the optimized, handwritten C verifier enforces the rule you
proved. [Signed template walkthrough][wallet]

**For every program and every witness, the model of the C verifier and
the RegScript specification agree** on acceptance, work spent and work
remaining. That lets you carry a proof about your script over to the C
implementation under the assumptions below. You can reason about keys,
signatures and bytes while the interpreter moves pointers and reuses
storage. [Universal theorem][theorem]

## What counts as the same answer?

**The witness contains the program.** Choose any two byte strings,
`stream` and `program`. When the output commits directly to the leaf,
the witness can be `[stream, program, [0xe9]]`. The program reads the
first item as data. The third item is the control block, here with no
Merkle siblings. Other witnesses can supply a longer path and an optional
fourth item, the annex, starting with `0x50`. [Witness layout][entry] · [Lean constructor][leaf-witness]

`ProgramReceipt.verifier_eq` covers every modeled transaction, every
32-bit input index, and every list of witness items. Omit the program
item or supply a program that fails to match the output’s commitment,
and both verifiers reject. They also agree when an authenticated program
contains a truncated instruction or runs out of work. [Public verifier][theorem] · [Bytecode scan][preflight]

The left side models the public C entry point. The right side converts
the specification’s result into the same three-field receipt. The budget
is 656 plus four times the serialized witness size in bytes.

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
Give it `0x78` and it accepts after 24 dispatches, spending 61 of its 832
units and leaving 771. Give it `0x79` and it reaches the last comparison,
fails, and reports zero for both work counters. Lean proves those exact
receipts. The native test runs both cases against the compiled C verifier.
[Lean proof][demo] · [Native test][native-test]

## How the proof gets past one instruction

Consider the loop’s `TAKE` instruction. In the specification, it removes
an item from a list and writes its bytes to a destination. In C, it borrows
a pointer to a cell, shifts the stack indices and releases the cell.
The destination can immediately reuse it. Could `TAKE` overwrite the very
bytes it is about to copy?

Lean checks that releasing the cell changes its length field and preserves
the borrowed bytes. After the write, the stack order and remaining work
agree with the specification. Each instruction proof establishes the same condition. If the two machines
start in agreement, they either fail together or agree on the state for
the next instruction. [Physical `TAKE` proof][take] · [Instruction proofs][simulation]

The initial scan finds the instruction boundaries in both arms of every
`IF`. A loop proof shows that every program admitted for execution
eventually returns. The protocol’s limits on size, nesting and work
apply. The proof adds no instruction-count cutoff.
[Scan coverage][coverage] · [Loop theorem][theorem]

## What has to be true outside Lean?

**C source and compiler.** The project’s *source importer* asks Clang to
print named declarations from the production C after preprocessing. For
the helper that rounds up a work charge, Lean checks the entire printed
definition against one that returns `(n + width - 1) / width`. Changing
the `1` to a `2` breaks that check. A second proof uses fixed-width
arithmetic to show the helper gives the specified charge at width 8 for
every permitted value length. Applying this result to a binary relies on
Clang printing the declaration faithfully, our model giving those C
operations their proper meaning, and correct compilation and linking.
The Lean specification itself must express the intended draft rules.
[Source importer][frontend] · [Rounding proof][charge]

**Caller and storage.** The caller supplies separate, immutable witness
items and valid, disjoint storage as required by the C API. The machine
has a 32- or 64-bit `size_t` and 1,015 cells backed at 520 bytes each
(15 registers and 1,000 shared stack slots). Cleanup must succeed. In a
checked example, a spend that would report 7 units spent and 949 remaining
instead rejects with zero counters if external storage cleanup fails.
[Workspace contract][resident] · [Cleanup example][cleanup]

**Host and cryptography.** The host must supply the correct spent output,
transaction fields, leaf and annex, with hash and curve functions that
match the specification. Lean checks which key, signature, message and
curve reach the Schnorr verifier. The theorem uses the digest fallback for
`CHAIN`. Separate proofs cover the native curve and OpenSSL chain adapters
under their backend contracts. A wallet that relies on signatures being
unforgeable makes a further cryptographic assumption. [Transaction functions][crypto] · [Curve adapter][curves] · [CHAIN adapter][chain]

## What a wallet can do with this

Once we have proved what the byte-and-loop program does in the
specification, the proof about its C implementation takes two more lines.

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

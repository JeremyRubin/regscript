# What Lean proves about the RegScript verifier

Give the handwritten RegScript verifier a witness byte of `0x78` for the
program below. It accepts, spends 61 work units, and leaves 554. Change
the byte to `0x79`. It rejects and reports zero for both counters.
We can run those two cases in C. For a witness we have never seen, Lean proves
that the source-level model of the handwritten verifier will give exactly
the receipt the RegScript specification prescribes.
The theorem holds for every submitted program and witness under the
workspace and host assumptions below. [Universal theorem][theorem] · [Native regression][native-test]

## What counts as the same answer?

The theorem compares two functions. On one side, `ProgramReceipt.verifyInput`
models the public C call, including witness admission, authentication,
the bytecode scan, execution, and the final checks. On the other,
`Host.checkInput` applies the RegScript rules to a transaction input.
Its result converts to a receipt with three fields. Let `B` be the initial
budget, 571 plus the serialized witness size in bytes. [Public verifier][theorem] · [Receipt definition][receipt]

In Lean, the pointwise statement is

```lean
ProgramReceipt.verifyInput resources scratch bits tx idx items =
  Receipt.ofLeaf (571 + Host.witnessSize items) (Host.checkInput tx idx items)
```

| Specification result | Accepted | Spent | Remaining |
| --- | --- | ---: | ---: |
| Rejection, including after partial execution | No | 0 | 0 |
| Preflight encounters a success marker | Yes | 0 | B |
| Normal success with R units left | Yes | B − R | R |

`ProgramReceipt.verifier_eq` covers **every program byte string and every
witness stream**, for every modeled transaction and every 32-bit input
index. Where is the program in the formula? `items` is the entire input
witness. For a register leaf its first item is the stream that `READ`
consumes, its second is the program, and its third is the control block.
An optional fourth item is the annex and starts with `0x50`. For example,
choose any two byte strings `stream` and `program` and set
`items = [stream, program, [0xe9]]`. That is the depth-zero case. The
same theorem covers control blocks with Merkle siblings and witnesses with
an annex. [Witness layout][entry] · [Lean witness constructor][leaf-witness]

Equality also covers **every malformed witness-item list**, even one with
no program item. The verifier authenticates the supplied program against
the spent output's commitment before scanning it. If the commitment
fails, both sides reject. For a witness that passes admission and
authentication, both sides apply the same scan and execution rules.
A missing input, a truncated instruction, and a
program that runs out of work are all covered. The protocol's
witness-size, nesting, and work limits still apply. The proof adds no
instruction-count cutoff. The C result also records dispatches, hash
calls and hash blocks for profiling. The equality covers the three
receipt fields in the table. [C interface][api] · [Preflight proof][preflight]

## How the proof gets past one instruction

Consider `TAKE`. The specification removes an item from a list and
writes its bytes to a destination. C looks up a cell through an array
of slot indices, charges for the access and shift, takes a pointer to
the bytes, moves the indices, and puts the cell on a free list. The
destination write can immediately reuse that cell. To prove the next
instruction sees the right value, Lean checks that releasing the cell
changes its length word while the borrowed bytes remain available for
the write. It also checks the resulting stack order and remaining work.
[Physical TAKE proof][take]

This is the rule the whole proof uses. Start from a valid verifier state
whose cells, readers and control frames represent a specification state.
Each instruction either fails in both machines or preserves their
agreement for the next step. Preflight establishes the instruction
boundaries for all executable code, including both arms of an `IF`.
The loop proof shows that every program admitted for execution reaches a
finite return, even when a short `REPEAT` body runs many times. The
public verifier then checks the stacks and the witness cursor before
publishing the receipt. [Coverage][coverage] · [Step simulation][simulation] · [Loop theorem][theorem]

## A byte that exercises both stacks and a signing site

The example starts with a transaction input whose spent output commits
directly to this leaf, with no Merkle siblings. The program reads one
witness byte and runs a loop four times. Each time, the true arm of an
`IF` pushes the byte onto the alternate stack, pops it onto the main
stack, takes it into register 1, and saves the current signature site
in register 2. The false arm contains one instruction. It never runs,
but it occupies a position in the signature-site numbering.

The initial `READ` occupies site 0. Each copy of the loop body occupies
six sites, so the four saves land at sites 5, 11, 17 and 23. The final
two comparisons require site 23 and byte `0x78`. This explains why
counting only the executed branch would produce the wrong answer, even
if every stack operation were correct. The successful execution has
24 dispatches and a budget of 615. Lean proves the exact receipts for
both witness bytes, and the native test checks them against the compiled
interpreter. [Checked example][demo] · [Signature-site rules][draft] · [C test][native-test]

## What has to be true outside Lean?

- **Input and workspace.** The C caller has already separated the witness
  items and supplies valid, immutable byte spans. The workspace and
  result storage obey the C API's disjointness rules. The theorem covers
  32- and 64-bit `size_t` with all 1,015 cells backed at 520 bytes each.
  Those cells hold 15 named registers and 1,000 slots shared by the stacks. Cleanup
  succeeds. This last condition is observable. A separate proof exhibits
  a spend with receipt `(true, 7, 639)` for which an external storage
  cleanup failure changes the public result to `(false, 0, 0)`.
  [Workspace contract][resident] · [Cleanup example][cleanup]
- **Host and cryptography.** The theorem installs the transaction's
  authentication and signature-digest functions. A C host must supply
  the corresponding spent output, transaction fields, leaf and annex
  context, and matching hash and curve services. The proof checks which
  key, signature, message and curve reach the Schnorr callback. It uses
  the digest fallback for `CHAIN`. Separate adapter proofs cover native
  curves and the OpenSSL chain accelerator under their stated backend
  contracts. Signature unforgeability is a separate cryptographic claim.
  [Transaction algorithms][crypto] · [Curve adapter][curves] · [CHAIN adapter][chain]
- **From source to binary.** During the build, Clang prints declarations
  from the production C files. Lean checks their supported shapes against
  the source models it executes. For example, the work-charging proof
  reads the rounding constant from the C helper and checks the
  fixed-width calculation on both supported word sizes. Applying the
  result to a shipped binary relies on Clang's preprocessing and
  printing, the correspondence between the modeled C operations and C
  semantics, and correct compilation and linking. Reviewers also have to
  check that the Lean specification expresses the intended draft rules. The native regression
  exercises this path for the example above. [Source importer][frontend] · [Work-charging proof][charge]

## What a wallet can do with this

A wallet still chooses what a script is supposed to authorize. For
example, a separate template proof shows that a signed key-hash spend
requires a signature over the transaction digest for **any** 20-byte key
hash inserted into the template. Verifier equality lets a wallet carry a
proved acceptance or rejection result over to the source-modeled
implementation under the same transaction and host assumptions. If a
script has a spending path its author overlooked, both interpreters can
faithfully accept it. [Signed template walkthrough][wallet] · [Wallet safety contract][safety]

To check the public theorem locally, run the following from the
repository root with the pinned Lean toolchain and a C11 Clang available.
The default build also checks the theorem's axiom report. It lists the
three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
[Build guide][guide] · [Axiom checks][checks]

```sh
cd lean
lake build
lake env leanchecker --fresh RegScript.CSourceProgramReceipt
```

[theorem]: ../lean/RegScript/CSourceProgramReceipt.lean
[entry]: ../register-script.md#entry-and-exit
[leaf-witness]: ../lean/RegScript/HostLeaf.lean
[native-test]: ../interpreter/conformance.py
[receipt]: ../lean/RegScript/NativeReceipt.lean
[api]: ../interpreter/register_script.h
[preflight]: ../lean/RegScript/CSourceScanPass.lean
[take]: ../lean/RegScript/CSourcePolicyStackAt.lean
[coverage]: ../lean/RegScript/CSourceProgramCoverage.lean
[simulation]: ../lean/RegScript/CSourceProgramSimulation.lean
[demo]: ../lean/RegScript/CSourceProgramReceiptDemo.lean
[draft]: ../register-script.md#transaction-signatures
[resident]: ../lean/RegScript/CSourceDest.lean
[cleanup]: ../lean/RegScript/CSourceWorkspaceFinish.lean
[crypto]: ../lean/RegScript/Concrete.lean
[curves]: ../lean/RegScript/CNativeCurveAdapter.lean
[chain]: ../lean/RegScript/CNativeHashChain.lean
[frontend]: ../lean/RegScript/CSourceFrontend.lean
[charge]: ../lean/RegScript/CSourceCharge.lean
[wallet]: ../web/proving-safety.html#certificate
[safety]: ../lean/RegScript/MiniscriptSafety.lean
[guide]: https://github.com/JeremyRubin/regscript/blob/main/lean/README.md
[checks]: ../lean/RegScript/Tests.lean

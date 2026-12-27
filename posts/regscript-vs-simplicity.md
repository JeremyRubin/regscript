# RegScript and Simplicity

For a seven-byte hashlock, RegScript rejects six bytes when it tries to
read the secret and eight bytes when it finds one left over at exit.
In Simplicity, neither value has the type declared for the witness. The
two languages enforce the same length in different places.

In RegScript, `READ r0 7` takes seven bytes from the witness stream.
`HASH r1 32 r0` hashes them and `VERIFY_EQUAL` compares the digest with
the one in the program. Running out of bytes during the read or leaving
bytes unread at the end makes the spend fail.
[`READ`](../register-script.md#op-read) ·
[`HASH`](../register-script.md#op-hash) ·
[`VERIFY_EQUAL`](../register-script.md#op-verify-equal) ·
[Run the hashlock](../web/playground.html?example=hashlock)

Simplicity checks the digest of a value whose type only holds seven
bytes. In Great Script Restoration (GSR), the secret arrives as a stack
item. The script checks its size, hashes it with `OP_SHA256`, and compares
the digest.
[RegScript assembly reference](../web/editor/reference.md) ·
[Simplicity types and witnesses](https://docs.simplicity-lang.org/)

| Design question | RegScript | Simplicity |
| --- | --- | --- |
| How does data move? | Instructions read named operands and write results to registers. Declared memory regions store values across iterations. | Each expression has an input and output type. Composition passes one expression’s output to the next, and pairing sends an input to two expressions. |
| How do you reuse code? | A loop can run one body several times. Several parts of the program can call the same routine. | A program can store one copy of an expression and use it in several places. Applying a function twice still requires two evaluations. |
| Where do hash operations come from? | The instruction set specifies hashing and its work charge. | A jet supplies an efficient implementation of a specified expression. Available jets matter when comparing concrete verifiers. |
| What constrains validation? | The interpreter charges executed operations against the spend’s work budget. Loop bounds and memory region capacities constrain the program. | Types and the finite program graph permit static bounds on evaluation cost and memory. |

A size comparison starts with a specific spend. Use the same signature
scheme revision, message, and public key, and count the bytes for the
program, witness data, and proof of commitment separately. A hash chain
shows why the breakdown matters. Sharing the loop body saves program bytes
while the verifier still hashes once per step. The GSR study includes
measured signature spends. A Simplicity example for the same signature
scheme is still pending.
[RegScript specification](../register-script.md) ·
[Simplicity implementation and semantics](https://github.com/BlockstreamResearch/simplicity) ·
[GSR signature measurements](regscript-vs-gsr.md)

RegScript Base, the C verifier, and the integrated Nano verifier can
all run the same spend. Lean checks that they agree on the outcome and
work recorded, including the charge for hash rounds inside an instruction.
The raw Nano version expresses the entire verifier as a single program
over bits. It takes the transaction and witness and produces a 161-bit
receipt. Lean proves that scalar Nano and Base agree for every
transaction, witness, and budget.
The proof includes direct calls, `BATCH`, and nested loops or conditions.

For example, a faster `PATH` has to produce the same intermediate
digests, read the same witness bytes, and charge the same work. The proof
covers both sources for the first node, the optional leaf hash, each
parent hash, and rejection if the witness runs out of sibling hashes.
[All-input receipt theorem](../lean/RegScript/Nano/Program/Receipt.lean) ·
[PATH instruction proof](../lean/RegScript/Nano/Path/Atom.lean) ·
[Running the specification of a RegScript spend](running-regscript-base.md) ·
[RegScript Base operation inventory](../studies/regscript-base.md)

## Executing dynamic code in Simplicity and RegScript

RegScript has no native equivalent of Simplicity’s [`disconnect`](https://blog.blockstream.com/disconnecting-simplicity-expressions/),
which lets a spender supply part of a program at redemption. We can
already build a version of it across inputs. By [reconstructing
`SIGHASH DEFAULT`](../web/editor/introspection-notes.md#reconstructing-the-transaction-digest),
one script can require another input to spend a [single-leaf P2MR
output](https://bips.dev/360/#script-validation) locked to a verifier
it approves. The scripts can pass messages using a return convention
of their own. For example, the verifier hashes its result and ends
with [`VERIFY_EQUAL`](../register-script.md#op-verify-equal) against a
digest fixed in its code. The first script reads the claimed result
from its own witness into a register and uses its hash to reconstruct
the exact verifier script it requires. Native `disconnect` could save
the extra UTXO and input, but I’m not convinced this pattern is common
enough to enshrine in consensus yet.

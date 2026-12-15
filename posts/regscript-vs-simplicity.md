# RegScript and Simplicity

Consider a coin that anyone can spend by revealing a seven-byte secret.
The output commits to its SHA-256 digest. Both languages can express
the same spending condition, but put the length check in different places.

In the RegScript playground, `READ r0 7` consumes seven bytes from the
witness stream. `HASH r1 32 r0` hashes them and `VERIFY_EQUAL` compares
the digest to a program constant. Successful completion requires the
stream to be exhausted. In Simplicity, the author can give the witness
a product type containing seven bytes, feed that value to SHA-256, and
assert equality with the constant. The witness type fixes the width
before evaluation. In GSR, the preimage arrives as a stack item. A script
can check its size, hash it with `OP_SHA256`, and compare the digest.
[RegScript assembly reference](../web/editor/reference.md) ·
[Simplicity types and witnesses](https://docs.simplicity-lang.org/)

| Design question | RegScript | Simplicity |
| --- | --- | --- |
| How does data move? | Instructions read named operands and write results to registers. Declared banks store values across iterations. | Each expression has an input and output type. Composition passes one expression’s output to the next, and pairing sends an input to two expressions. |
| How do you reuse work? | Counted repeats execute a body multiple times. Routines let call sites share instructions. | A program graph can share a subexpression. Composing a function with itself twice can share its encoding while still evaluating it twice. |
| Where do hash operations come from? | The instruction set specifies hashing and its work charge. | A jet supplies an efficient implementation of a specified expression. Available jets matter when comparing concrete verifiers. |
| What constrains validation? | The interpreter charges executed operations against the spend’s work budget. Loop bounds and bank capacities constrain the program. | Types and the finite program graph permit static bounds on evaluation cost and memory. |

A size comparison needs a concrete spend. For a signature verifier,
fix the signature scheme revision, signed message and public key, then
report the serialized program, witness data and commitment proof
separately. A repeated hash chain illustrates why these measurements
matter. Sharing its body can save program bytes while the validator
still hashes once per step. The GSR study includes measured spends.
A corresponding Simplicity signature fixture is pending.
[RegScript specification](../register-script.md) ·
[Simplicity implementation and semantics](https://github.com/BlockstreamResearch/simplicity) ·
[GSR signature measurements](regscript-vs-gsr.md)

A RegScript implementer can run the same authenticated spend in the
regular C verifier, RegScript Base and the integrated Nano verifier.
A Lean theorem equates the public receipt, including the work charged
when a CHAIN or PATH instruction performs many private hash rounds.
For a closer look at the computation inside one round, the SHA-256
lowering gives an executable NAND circuit for the full compression
function. An implementer can check both the output bits and the public work
charged to the spend after an optimization.
[Running the specification of a RegScript spend](running-regscript-base.md) ·
[RegScript Base operation inventory](../studies/regscript-base.md)

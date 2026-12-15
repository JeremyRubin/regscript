# Running the specification of a RegScript spend

A wallet opens a hash-based signature by hashing a value repeatedly.
In RegScript it can put one `CHAIN` instruction in the committed
program. A C verifier can prepare the common prefix once and reuse
it. But a wallet author trying to prove what the coin accepts needs a
precise answer to a smaller question. Which bytes go into each round?

RegScript Base answers that question with a verifier you can run. It
accepts the same declared-bank leaf as the C interpreter. Give it the
transaction, spent outputs, witness, input index and available ticks,
and it returns the decision and the work receipt. A Lean theorem connects
that entry point to the source model of the C verifier.
[Run the two-instruction example](../lean/README.md#run-regscript-base) ·
[Entry theorem](../lean/RegScript/BaseModeProof.lean)

## One instruction, two rounds

Take a chain with a one-byte counter, a 16-byte state, start index 3
and end index 5. Its complete round computation is

```text
s4 = first16(SHA256(prefix || 03 || s3))
s5 = first16(SHA256(prefix || 04 || s4))
```

The intermediate truncation matters. Carrying the full first digest into
round two would commit the wallet to a different signature scheme.
Equal start and end indices give back the initial state. The outer
instruction still checks the prefix and charges setup. Base expresses
the rounds with a bounded fold. The same fold runs PATH, where the low
bit of the index chooses the child order and each level consumes a
sibling. The round proofs cover arbitrary initial values. For PATH they
also account for the remaining input.
[Executable rounds and proofs](../lean/RegScript/BaseRounds.lean) ·
[Outer instruction handlers](../lean/RegScript/ReleaseOrdinary.lean)

Charging each private iteration as another Script instruction would
create a consensus difference. An exactly funded signature could pass in
C and fail in Base. The public instruction owns its tariff in both modes.
On the published FIPS signature fixture, Base spent 8,731 ticks across
871 dispatches and counted 2,116 hashes and 4,299 compression blocks.
Those numbers let an implementer compare the result of optimizing
the verifier while the wallet keeps the same program and witness.
[Signed SLH-DSA spend](../slh-dsa-sha2-128s-script.md) ·
[Receipt replay](../lean/check_spends.py)

## How small should the language be?

A bounded fold with an index is worth having inside Base even if a script
author never asks to encode it. It gives CHAIN and PATH a common
termination argument. Word rotations are worth keeping for another
reason. They let the executable SHA-256 definition use ordinary 32-bit
arithmetic. In a local arm64 macOS run, the compiled Base runner returned
the FIPS receipt in about 13 ms. That was the median of ten requests
after one warm-up in the same process, including JSON and pipe I/O.
It measures replay of this fixture. Consensus work is still 8,731 ticks.
[SHA-256 word implementation](../lean/RegScript/Hash.lean)

RegScript NanoBase explores a different question. How few operations
does a proof of a small computation need? Its six-bit XOR example
uses four NAND writes. Lean proves the output for every pair of input
bits and every initial scratch value. A second theorem uses it to recover every
output bit of RegScript’s byte-string XOR, including the zero padding
when the operands differ in length. The executable verifier processes
a SHA-256 round a word at a time. A general translation from Base to
NanoBase remains open. [XOR refinement proof](../lean/RegScript/NanoBaseXor.lean)

## What this buys a wallet author

Simplicity also gives contract authors a formal language and efficient
operations called jets. RegScript offers a different object for a proof:
a register program with a witness cursor, bounded banks and an explicit
work balance. A wallet can reason that a signature path consumes the
right siblings and accepts at a specific balance. The verifier theorem
then carries the public outcome across to the C source model under its
workspace and host assumptions. Cryptographic providers, compiler
lowering and transaction admission have their own boundaries.
[Simplicity jets](https://docs.simplicity-lang.org/documentation/jets/) ·
[Verifier assumptions](../lean/README.md#coverage-of-the-current-release)

You can try the budget boundary directly. Replay a signed spend with
its measured tick cost, then subtract one tick. The Base corpus check
does both for 52 raw spends and three 4HALF presentations. It also
alters the committed program while retaining the original control
block. Each rejected input must return a zero balance and zero receipt.
The replay exercises the executable. The entry theorem quantifies over
the transaction, witness and incoming balance.
[Operation inventory](../studies/regscript-base.md) ·
[Authenticated verifier](../lean/RegScript/BaseMode.lean)

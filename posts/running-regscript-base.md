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
arithmetic. NanoBase can express the additions with a carry network
and the Boolean functions with NAND gates. The executable Nano hash
backend packs 32 independent gates into one word operation. Lean proves
the result equal to Base SHA-256 for every message. Substituting that
digest at the verifier entry preserves acceptance and every receipt field.
[Word circuits](../lean/RegScript/NanoWord.lean) ·
[Digest substitution](../lean/RegScript/BaseMode.lean)

## How fast are the executable paths?

Each measurement starts with the same parsed one-input transaction, raw
witness and incoming tick balance. Each verifier authenticates the leaf
and computes the signature message during the timed call. The regular C
verifier uses its native OpenSSL and libsecp256k1 providers, including the
CHAIN accelerator. Base uses the executable Lean specification compiled
to native code. **Base with Nano SHA** replaces SHA-256 round arithmetic
throughout authentication and execution. The scanner, bank storage and
curve arithmetic in that column run in Base.

| Authenticated spend | Base with Nano SHA | Base | Regular C |
| --- | ---: | ---: | ---: |
| Signed key hash | 2.13 ms | 2.08 ms | 0.0185 ms |
| SHRINCS stateful | 2.18 ms | 1.61 ms | 0.0156 ms |
| SLH-DSA FIPS 205 | 17.56 ms | 12.60 ms | 0.0927 ms |

On the FIPS spend, the Nano hash backend took 1.39 times the Base
latency. Base took 136 times the regular C latency. All three verified
the same signature. Each also rejected a changed prevout commitment and
a budget one tick below the measured cost.

These are median times per verification over seven interleaved, warmed
batches on arm64 macOS (Darwin 24.6.0), with Lean 4.33.1, Apple Clang 16,
OpenSSL 3.6.2 and libsecp256k1 0.6.0. Fixture generation, process startup
and I/O occur outside the timer. From `lean/`, run
`python3 -B bench_modes.py` to reproduce the comparison. A full NanoBase
latency requires an executable lowering of the scanner, storage,
transaction framing, control flow and remaining opcode bodies.
[Benchmark](../lean/bench_modes.py) · [Lowering coverage](../studies/regscript-base.md)

With `--nano-frame`, the verifier also runs frame dispatch, splits CALL and extended bank
distance digits, and checks spent-script bytes in NanoBase. The same seven-batch benchmark produced these median
latencies. Reproduce this run with `python3 -B bench_modes.py --nano-frame`.

| Authenticated spend | Partial Nano | Base | Regular C |
| --- | ---: | ---: | ---: |
| Signed key hash | 2.343 ms | 2.292 ms | 0.01979 ms |
| SHRINCS stateful | 2.304 ms | 1.707 ms | 0.01588 ms |
| SLH-DSA FIPS 205 | 19.045 ms | 13.827 ms | 0.09700 ms |

The first column still includes Base operand decoding, scan traversal, bank
storage, transaction framing, control flow and curve verification.
[Frame dispatch and its refinement proof](../lean/RegScript/NanoFrame.lean)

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

# Running the specification of a RegScript spend

Can a faster verifier change whether a coin can be spent? Suppose a
wallet funds a hash-based signature check with exactly enough work to
run it. A verifier that computes the right hash but charges one extra
tick can reject a valid spend.

Lean proves that the bounded program that operates on bits and the
executable RegScript Base verifier return the same result for every
transaction, input index, witness and starting budget. The result
includes both the spending decision and the work counters. The proof
starts with the transaction fields and witness bytes, so it covers
reading the program, authenticating it and running its instructions.
The C source model gives the same public result when its workspace is
available and its host finalizer succeeds.
[Whole-spend theorems](../lean/RegScript/NanoProgramReceipt.lean) ·
[Run the two-instruction example](../lean/README.md#run-regscript-base)

## One instruction, two rounds

The [`CHAIN` instruction](../register-script.md#op-chain) hashes a value repeatedly. Take a chain with a one-byte counter, a 16-byte state, start index 3
and end index 5. Its complete round computation is

```text
s4 = first16(SHA256(prefix || 03 || s3))
s5 = first16(SHA256(prefix || 04 || s4))
```

The intermediate truncation matters. Carrying the full first digest into
round two would commit the wallet to a different signature scheme.
Equal start and end indices give back the initial state. The outer
instruction still checks the prefix and charges setup. Base expresses
the rounds with a bounded fold. The same fold runs [`PATH`](../register-script.md#op-path), where the low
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

The table reports median wall time per authenticated spend. Every column
starts with the same parsed transaction, spent output, raw witness and
tick balance. The timed call checks the commitment, constructs any required
signature message, executes the selected path and returns the receipt.
The early-success case stops during the structural scan. The C
column uses OpenSSL, libsecp256k1 and the CHAIN accelerator. The two Lean
columns are native executables.

| Spend | Integrated Nano | Base | Regular C | Nano / Base | Base / C | Nano / C |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Early SUCCESS | 390.48 µs | 13.61 µs | 2.02 µs | 28.7× | 6.73× | 193× |
| Signed key hash | 2,175.24 ms | 2.423 ms | 21.48 µs | 898× | 113× | 101,259× |
| SHRINCS stateful | 7.678 ms | 1.874 ms | 19.29 µs | 4.10× | 97.2× | 398× |
| SLH-DSA FIPS 205 | 59.660 ms | 15.162 ms | 119.89 µs | 3.93× | 126× | 498× |

The signed key-hash example runs a curve signature in all three modes.
Nano evaluates the point formulas with limb arithmetic. The C verifier
calls its optimized curve provider. The two hash-based signatures instead
spend most of their time in repeated SHA-256 rounds. These three workloads
give markedly different answers to how expensive the smaller model is.

The Nano column measures `--nano`, which schedules instructions using
structured Lean state and runs proved packed implementations of several
circuits. `--nano-raw` runs a second representation of the same verifier.
Its input pins hold the transaction fields, input index, witness and
budget. A single bounded program selects the spent script, authenticates
and scans the leaf, builds its banks, executes the main and its callees,
and publishes the receipt. The raw and 4HALF branches stream the TapLeaf
through the same SHA-256 workspace. A register write records just the
bits it touches. Lean checks both implementations against the bit-register
semantics.
[Integrated verifier](../lean/RegScript/NanoVerifier.lean) · [Closed bit-register program](../lean/RegScript/NanoRawVerifier.lean)

The scalar entry has its own timings. A one-byte READ crosses the ordinary
scanner, meter, register write and stream-exhaustion check. The signed-key
spend executes eight instructions, runs a transaction sighash and verifies
a Schnorr signature. For that spend the public receipt records 246 ticks,
1,146 remaining, eight dispatches, one hash call and one hash block.

With indexed physical frames, `--nano-raw` verified the full FIPS-205
spend in **12.592 seconds** on arm64 macOS with Lean 4.33.1. The same
single-pass benchmark measured 14.470 ms for Base and 110 µs for C.
All three returned the same seven receipt fields. The scalar evaluator
now looks up pins by physical address and shares the source frame when
copying between disjoint pin ranges.
[Physical pin store](../lean/RegScript/NanoPinStore.lean) · [Scalar copies](../lean/RegScript/NanoCheckedLoad.lean)

The following measurements predate the indexed frame implementation.

| Spend | Scalar Nano | Base | Regular C | Scalar / Base | Base / C | Scalar / C |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Early SUCCESS | 16.05 µs | 13.50 µs | 2.03 µs | 1.19× | 6.65× | 7.90× |
| One-byte READ | 8.407 ms | 19.56 µs | 2.42 µs | 430× | 8.09× | 3,479× |
| CALL and BATCH over a shared deque | 619.857 ms | 35.22 µs | 3.76 µs | 17,601× | 9.36× | 164,796× |
| HASH, CHAIN and PATH | 49.775 ms | 22.28 µs | 1.64 µs | 2,234× | 13.54× | 30,260× |
| Signed key hash | 6.058 s | 4.168 ms | 35.90 µs | 1,454× | 116× | 168,731× |
| SHRINCS stateful | 148.524 s | 3.740 ms | 28.99 µs | 39,707× | 129× | 5,124,154× |
| SLH-DSA FIPS 205 | 41 min 22 s | 19.056 ms | 753.00 µs | 130,273× | 25.31× | 3,296,703× |

Early SUCCESS, READ and signed key hash used three timed batches at
`0be17697`. The CALL/BATCH run used three batches with the routine
cursor save at `e60ede0f`. It calls two routines and visits the same
two-entry deque twice. SHRINCS used one timed batch at `f7c31dc6`.
Its scalar receipt records 1,199 ticks spent, 3,165 remaining, 180
dispatches, 252 hash calls and 512 compression blocks. The FIPS receipt
records 8,731 ticks spent, 24,805 remaining, 871 dispatches, 2,116 hash
calls and 4,299 compression blocks. The FIPS row used one in-process verification per mode at
`0be17697`, with concurrent proof builds. The scalar timer returned
2,482.417 seconds. A separate receipt replay at `1400f1a1` took
1,881.708 seconds including startup. The table uses the single-pass
measurement for each of its three FIPS columns.

On the CALL/BATCH spend, all four verifiers also reject a change to
the second witness byte. From `lean/`, these commands reproduce the timed routine and signature runs.

```sh
python3 -B bench_modes.py --nano-raw --spend hash-chain-path --samples 3
python3 -B bench_modes.py --nano-raw --spend call-batch-bank --samples 3
python3 -B bench_modes.py --nano-raw --spend shrincs-stateful --samples 1 --timeout-seconds 900
python3 -B bench_modes.py --nano-raw --spend fips --single-pass --timeout-seconds 60
```

The last command times one verification in each mode and checks all seven
receipt fields. It skips calibration and warmup so a long scalar spend
only runs once. Parsing the fixture still happens outside the timer.

The native evaluator follows live scanner ranges, applies SHA-256 to
the bytes read from the circuit pins and packs curve arithmetic. Lean
checks these substitutions against execution of the closed bit program.
[Raw evaluator](../lean/RegScript/NanoRawEvaluation.lean) · [Gate evaluator](../lean/RegScript/NanoSparseFrame.lean)

## What the last instruction had to prove

Consider the measured HASH/CHAIN/PATH spend above. CHAIN produces a
four-byte node. PATH takes that node from a register, hashes the leaf,
then consumes two four-byte siblings from the witness. At index one the
first sibling goes on the left. At the next level the shifted index is
zero, so the second sibling goes on the right. Changing the last sibling
byte makes the final root comparison reject. All four runners accept the
original with 784 ticks remaining and reject the changed witness.
[Fixture with expected root](../lean/bench_vm.py) · [Receipt replay](../lean/check_raw_boundaries.py)

The general proof also covers the selector that reads the initial node
directly from the witness. In that case the first sibling starts one node
width later. A register or bank read leaves the witness cursor in place,
although a bank read can spend ticks. The instruction proof tracks both
paths to the same parent hash loop. A short node or sibling tape rejects.
On success the next instruction sees the same root, unread witness bytes
and remaining budget in both machines.
[Operand selection](../lean/RegScript/NanoPathChoice.lean) ·
[Witness and register node proofs](../lean/RegScript/NanoPathNode.lean)

This was the last opcode needed for the scanner proof. For each funded
program, Lean takes the instructions the scanner can reach in main and
in its routines and supplies the matching machine-step proof. That lets
a wallet author prove a spending condition at the Base level and carry
a statement about its public receipt to scalar NanoBase. A verifier
implementer can run the fast C path on the same inputs and compare all
seven fields, including the decision on malformed witnesses.

The three statements are `RawSpend.verify_eq` for the two verifier
entries, `RawSpend.program_eq` for the closed bit program, and
`RawSpend.cSource_eq` for the source-linked C entry under the workspace
and finalizer contract. Their Lean axiom reports include the native
bit-vector decision procedure used for word and circuit lemmas.
[Read the theorem statements](../lean/RegScript/NanoProgramReceipt.lean) ·
[Bank and routine regression spends](../lean/check_raw_boundaries.py)

To reproduce the comparison, run `python3 -B bench_modes.py --samples 5` in `lean/`.
The harness warms and calibrates each executable, rotates execution
order over five batches, and checks the result on every iteration.
It also checks rejection with a changed prevout commitment and a budget
one tick short. Fixture construction and process startup occur outside
the timer. This run used revision `6136717f` on arm64 macOS (Darwin
24.6.0), Lean 4.33.1, Apple Clang 16, OpenSSL 3.6.2 and libsecp256k1
0.6.0. Other Lean builds were running on the machine during this sample.
The `--nano-hash` and `--nano-frame` flags time the earlier
partial substitutions. [Benchmark harness](../lean/bench_modes.py)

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

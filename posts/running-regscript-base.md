# Running the specification of a RegScript spend

The timings and equivalence results below use the earlier instruction
set. The [active receipt comparison](../lean/README.md#replay-current-spend-fixtures)
checks current programs against the public interpreter and explains
how the scanner can accept a spend without executing its instructions.

Two verifiers can compute the same hash and still disagree about a spend.
Suppose a signature check uses the entire work budget. Charge one extra
tick, the smallest unit of work, and the spend fails.

The RegScript BIP defines the spending language and its consensus rules.
The project has a reference verifier written in Lean, RegScript Base,
and a handwritten C interpreter. For `HASH r1 32 r0;`, Base describes
how to read the bytes in `r0`, compute SHA-256, and write the digest to
`r1`. NanoBase expresses the same computation with bit registers and
Boolean gates. The C interpreter can call an optimized hash function.
[RegScript BIP](../register-script.md) · [C interpreter](../interpreter/README.md)

[![The RegScript BIP specifies the language used by Base, the Lean reference verifier, and the C interpreter. NanoBase expresses Base’s rules in bits. Lean proves both NanoBase and the C source model return the same receipt as Base.](regscript-verification-layers.svg){: .article-diagram}](regscript-verification-layers.svg)

The dashed lines mark the proof connections. Lean proves that the
integrated Nano evaluator (`--nano`) and the closed bit program behind
`--nano-raw` return the same **receipt** as Base. The receipt records
whether the spend passes and how much work it uses, including hash
calls. The theorems cover the whole spend, from matching the program
to the output commitment through running its instructions.
[Integrated Nano proof](../lean/RegScript/Nano/Verifier.lean) ·
[Closed bit program proof](../lean/RegScript/Nano/Program/Receipt.lean)

Lean also proves the same receipt equality for the source-linked C
model under the workspace and host assumptions. Applying that result
to a C binary depends on the compiler, linker, and runtime environment.
[C equivalence theorem](../lean/RegScript/BaseModeProof.lean) ·
[Proof assumptions](../lean/README.md#what-the-proof-assumes) ·
[Run Base](../lean/README.md#run-regscript-base)

## One instruction, two rounds

Start with a 16-byte value `s3`. Run `CHAIN` with a one-byte counter that
starts at 3 and stops before 5. Each round hashes the prefix, counter,
and current value, then keeps the first 16 bytes of the digest.
[`CHAIN` specification](../register-script.md#op-chain)

```text
s4 = first16(SHA256(prefix || 03 || s3))
s5 = first16(SHA256(prefix || 04 || s4))
```

Round two uses the 16 bytes in `s4`. Using the full digest would change
the signature scheme. When the start and end are equal, `CHAIN` returns
the starting value after checking the prefix and charging for setup.

Base runs the rounds in a loop with a fixed upper bound. `PATH` uses the
same loop structure to compute a Merkle root. Each round reads one sibling
hash and uses the low bit of the index to decide which child goes first.
Lean checks the rounds for every starting value and tracks the bytes
`PATH` leaves unread.
[`PATH` specification](../register-script.md#op-path) ·
[Executable rounds and proofs](../lean/RegScript/BaseRounds.lean) ·
[Instruction handlers](../lean/RegScript/ReleaseOrdinary.lean)

Both verifiers charge for the `CHAIN` instruction as a whole. If Base
charged each round as another instruction, a spend with exactly enough
ticks could pass in C and fail in Base. The current 167-byte FIPS 205 program
uses a newer `CHAIN` encoding. In the active Lean interpreter, the unpadded spend used 7,815 ticks, executed 392 instructions,
called SHA-256 2,130 times, and processed 4,326 SHA-256 blocks.
Base and Nano use the fixed-slot comparison program, whose explicit
reads fit the older instruction set.
[Signed SLH-DSA spend](../slh-dsa-sha2-128s-script.md) ·
[Receipt replay](../lean/check_spends.py)

## How small should the language be?

Base gives `CHAIN` and `PATH` the same loop structure so one proof can
show that both finish within their limits. Its SHA-256 implementation
works with 32-bit words. NanoBase gives each bit its own numbered slot.
Its NAND instruction reads two slots and writes a result bit. A NAND gate
outputs zero when both inputs are one, and one otherwise.

![Four NAND gates compute XOR. They write bit 2 from bits 0 and 1, bit 3 from bits 0 and 2, bit 4 from bits 1 and 2, and bit 5 from bits 3 and 4.](nanobase-xor-circuit.svg){: .article-diagram}

Read the diagram from top to bottom. Each wire carries one bit. The
first gate writes bit 2, which feeds two more gates. The last gate
writes bit 5, which is one exactly when the inputs differ. This is the
four-instruction XOR in NanoBase. A circuit draws the dependencies as
wires. NanoBase records the same dependencies as numbered reads and
writes. [NanoBase XOR and its Lean proof](../lean/RegScript/Nano/Base.lean)

The same correspondence applies to larger computations. Wire a
bounded loop as successive copies of its body, with each copy taking
the state from the previous one. A branch can use its condition bit to
select which arm's state to pass on. The closed NanoBase verifier uses
the public input shape to set its storage and bounds. The transaction
and witness bytes are still inputs to that program.
[Closed bit-register program](../lean/RegScript/Nano/Raw/Verifier.lean)

The Nano hash evaluator can compute the same NAND operation on 32
pairs of bits with one word operation. Lean proves that the digest
agrees with Base SHA-256 for every message. Substituting the evaluator
therefore preserves the verification receipt.
[Word circuits](../lean/RegScript/Nano/Values/Word.lean) ·
[Digest substitution](../lean/RegScript/BaseMode.lean)

## How fast are the executable paths?

The biggest timing gap comes from one Schnorr signature. Integrated
Nano took 2.18 seconds on the signed key-hash spend. Base took 2.42 ms
and C took 21.48 µs. Nano computes the point formulas in machine words.
C calls an optimized curve library. On the FIPS 205 spend, where most
of the work is SHA-256, integrated Nano took about four times as long
as Base.

Each row uses the same transaction, spent output, witness, and starting
budget in all three verifiers. The median includes commitment checking,
signature digest construction, and program execution. Base and integrated
Nano run as native Lean executables. The C verifier uses OpenSSL,
libsecp256k1, and its `CHAIN` accelerator.

| Spend | Integrated Nano | Base | Regular C | Nano / Base | Base / C | Nano / C |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Early SUCCESS | 390.48 µs | 13.61 µs | 2.02 µs | 28.7× | 6.73× | 193× |
| Signed key hash | 2,175.24 ms | 2.423 ms | 21.48 µs | 898× | 113× | 101,259× |
| SHRINCS stateful | 7.678 ms | 1.874 ms | 19.29 µs | 4.10× | 97.2× | 398× |
| SLH-DSA FIPS 205 | 59.660 ms | 15.162 ms | 119.89 µs | 3.93× | 126× | 498× |

The Nano column uses `--nano`. Lean runs the verifier and calls faster
word-based evaluators for several bit circuits. The `--nano-raw` mode
expresses the whole verifier as one bounded bit program. Its inputs are
the transaction fields, input index, witness, and budget. It finds the
spent output, checks the program commitment, prepares the memory regions, and
runs the program and any routines it calls. The CLI limits `--nano-raw`
to raw witnesses. Base and `--nano` also accept resident compact Zstd
through the same C decoder. A register
write records only the bits it updates. Lean checks that these evaluators
follow the bit-level rules.
[Integrated verifier](../lean/RegScript/Nano/Verifier.lean) · [Closed bit-register program](../lean/RegScript/Nano/Raw/Verifier.lean)

The scalar evaluator has its own timings. Even a one-byte `READ` must
pass the scan, check the budget, write a register, and check for leftover
witness bytes. The current signed key-hash spend executes eight instructions,
computes a transaction digest, and verifies a Schnorr signature. It uses
246 ticks and leaves 1,126. It records one hash call and one SHA-256 block.

Using the newer storage layout, `--nano-raw` verified the full FIPS 205
spend in **12.592 seconds** on arm64 macOS with Lean 4.33.1. The same
single-pass benchmark measured 14.470 ms for Base and 110 µs for C.
All three returned the same seven receipt fields. The scalar evaluator
now looks up bits by their storage addresses and can reuse the source
frame when it copies bits between separate ranges.
[Physical pin store](../lean/RegScript/Nano/Storage/PinStore.lean) · [Scalar copies](../lean/RegScript/Nano/Storage/CheckedLoad.lean)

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

The early `SUCCESS`, one-byte `READ`, and signed key-hash examples each
used three timed batches at `0be17697`. The `CALL` and `BATCH` example
used three batches at `e60ede0f`. It calls two routines and visits the
same two-entry memory region twice.

SHRINCS used one timed batch at `f7c31dc6`. Run the SHRINCS benchmark
at that revision to use its explicit witness reads. Both current
SHRINCS programs use direct `CHAIN` operands. The benchmark refuses
to report a timing when a verifier returns the wrong receipt.
The earlier SHRINCS scalar run used 1,199
ticks with 3,165 left, executed 180 instructions, and recorded 252 hash
calls and 512 SHA-256 blocks. The earlier FIPS run spent 8,731 ticks and
had 24,805 left. It recorded 2,116 hash calls and 4,299 SHA-256 blocks.

The FIPS row times one verification per mode at `0be17697`, while other
proof builds were running. The scalar run took 2,482.417 seconds. A
separate replay at `1400f1a1` took 1,881.708 seconds including startup.

All four verifiers reject the `CALL` and `BATCH` example when the second
witness byte changes. Run these commands from `lean/` to time the hash,
routine, and signature examples. The current SHRINCS and FIPS programs
use integrated Nano. The historical scalar circuit cannot decode their
direct `CHAIN` operands.

```sh
python3 -B bench_modes.py --nano-raw --spend hash-chain-path --samples 3
python3 -B bench_modes.py --nano-raw --spend call-batch-bank --samples 3
python3 -B bench_modes.py --spend shrincs-stateful --samples 1
python3 -B bench_modes.py --spend fips --single-pass
```

The last command times one verification in each mode and checks all seven
receipt fields. It skips calibration and warmup so a long spend
only runs once. Parsing the fixture still happens outside the timer.

The native evaluator uses the scan to find instruction ranges, hashes
bytes from the bit program, and runs curve arithmetic in machine words.
Lean checks each shortcut against the bit program.
[Raw evaluator](../lean/RegScript/Nano/Raw/Evaluation.lean) · [Gate evaluator](../lean/RegScript/Nano/Circuit/SparseFrame.lean)

## What the last instruction had to prove

In the timed hash example, `CHAIN` produces a four-byte value. `PATH`
reads that value from a register, hashes it, and reads two four-byte
sibling hashes from the witness. The index starts at one, so the first
sibling goes on the left. Shifting the index gives zero, so the next
sibling goes on the right. All four runners accept with 784 ticks left.
Change the final sibling byte and the root comparison fails in all four.
[Fixture with expected root](../lean/bench_vm.py) · [Receipt replay](../lean/check_raw_boundaries.py)

`PATH` can also read its starting value from the witness. The first
sibling then starts after that value. Reading from a register or memory region
keeps the witness position fixed, though a memory read can cost ticks.
Lean checks both ways of getting the starting value. The spend fails if
the witness ends before the value or a sibling is complete. On success,
both verifiers leave the same root, unread bytes, and work balance for
the next instruction.
[Operand selection](../lean/RegScript/Nano/Path/Choice.lean) ·
[Witness and register node proofs](../lean/RegScript/Nano/Path/Node.lean)

`PATH` completed the proof that every instruction reached by the scan
behaves the same in Base and NanoBase. Lean matches the two verifiers
one instruction at a time, including instructions in called routines.
The comparison also covers malformed witnesses. An implementer can run
the fast C verifier on the same inputs and compare all seven fields.

`RawSpend.verify_eq` compares the two verifier entry points.
`RawSpend.program_eq` covers the single bit program. `RawSpend.cSource_eq`
covers the C source model under the workspace and cleanup assumptions.
The original Lean axiom reports included a native bit-vector decision
procedure. The [current checks](../lean/CheckActive.lean) permit only
propositional extensionality, choice and the quotient axiom in the
active comparisons.
[Read the theorem statements](../lean/RegScript/Nano/Program/Receipt.lean) ·
[Memory region and routine regression spends](../lean/check_raw_boundaries.py)

To run the current comparison, use `python3 -B bench_modes.py --samples 5`
in `lean/`. The harness warms up each executable and chooses how many
iterations to time. It rotates the execution order across five batches
and checks the receipt on every iteration.
It also checks rejection with a changed prevout commitment and a budget
one tick short. Fixture construction and process startup occur outside
the timer. This run used revision `6136717f` on arm64 macOS (Darwin
24.6.0), Lean 4.33.1, Apple Clang 16, OpenSSL 3.6.2 and libsecp256k1
0.6.0. Other Lean builds were running on the machine during this sample.
The `--nano-hash` and `--nano-frame` flags time the earlier
partial substitutions. [Benchmark harness](../lean/bench_modes.py)

## What this buys a wallet author

A wallet author can prove in Base that a signature check reads the right
Merkle siblings and succeeds with a specific work budget. The verifier
theorem gives the same result for the C source model under its workspace
and host assumptions. The release proof notes explain what the theorem
assumes about cryptography, compilation, and transaction admission.
[Verifier assumptions](../lean/README.md#coverage-of-the-current-release)

Replay a signed spend with the exact number of ticks it needs. It passes.
Subtract one tick and it fails. The [Base tests](../lean/check_spends.py) check both cases for
raw spends and their smaller compact Zstd presentations. They also change the program
while keeping the original control block. Each rejection returns a zero
balance and zero receipt. The comparison assumes a common decoder.
The current default CLI checks scheduled VM page reads as well.
The resident modes reject scheduled presentations.
[Operation inventory](../studies/regscript-base.md) ·
[Authenticated verifier](../lean/RegScript/ActiveBase.lean)

[One circuit, two ways to spend a branch](clocking-nanobase.md) follows
a witness-dependent choice through the symbolic compiler and the clocked
NanoBase verifier.

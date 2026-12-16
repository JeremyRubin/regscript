# Reusable RegScript routines for Recursive Stwo

This page describes the ScriptNum routine experiment at `e93dc658`.
A later fixed-word routine program uses leaf version `0xf6` and
compresses to **6,054 bytes** with the same 4HALF format. Both the C and
Python verifiers replay that later program. The current declared-bank
leaf runs the same Stwo proof with a different program and layout.
[Fixed-word routine replay](release.md) ·
[Current Stwo measurements](../../declared-deque-results.md)

Keeping extension-field products in shared routines and specializing
operand-distance predictors gives a **7,740-byte program item** under
the P2MR byte grammar and a **6,113-byte item** under 4h. The following
scalar compilation is the common baseline for the two changes.
[Compiler size breakdown and matched timings](schedules.md)

The scalar compiler verifies the pinned Recursive Stwo proof with a **13,412-byte
program item**. Optimized macro GSR takes **24,619 bytes** with the same
P2MR byte grammar. The complete depth-zero spends weigh **238,697 WU**
and **250,067 WU**, respectively. Both carry all 224,896 bytes of the
original proof and hints. RegScript saves 11,207 program bytes (45.5%)
and 11,370 transaction WU (4.55%). GSR serializes 56 proof and hint
items, each with a three-byte length. RegScript serializes the same
bytes as one stream with a five-byte length, saving the other 163 WU.
[Frozen proof and profile](../replay.py) · [P2MR byte grammar](../transport/README.md)

## Matched native validation

| Spend | Full program item | Transaction WU | Median ms per validation | Batch range ms |
| --- | ---: | ---: | ---: | ---: |
| RegScript routines, grammar P2MR | **13,412** | **238,697** | **5.663** | 5.636–5.694 |
| Optimized macro GSR, grammar P2MR | 24,619 | 250,067 | 12.187 | 12.161–12.236 |
| RegScript routines, raw P2MR | 105,861 | 331,148 | 5.600 | 5.551–5.629 |
| Optimized macro GSR, original Taproot presentation | 44,345 | 269,825 | 12.093 | 12.063–12.227 |

All four spends ran on one Apple M4 in one executable with Core's ARM
SHA-256 backend. Each median covers nine rotating batches of sixteen
validations. Timing begins with a parsed transaction and prepared
transaction context.
Both compressed P2MR rows hash the supplied item, check the expansion
bound, decode with the same C grammar decoder, authenticate the decoded
leaf and execute the proof. The GSR adapter sets the depth-zero P2MR
context and calls the pinned optimized `EvalTapleaf0xC2` and final
stack check. GSR spends 1,327,381,156 of its 2,500,670,000 funded
varops. The two VMs' work meters have different units. Full spend
weights come from serialized transactions. Both routine presentations
and the GSR P2MR adapter are experimental.
[Batch timings and replay receipts](native-m4.json) · [GSR adapter](gsr_p2mr.h) ·
[Native harness](../native_bench.cpp)

## What changed in the program

The earlier compiler emitted register setup, spill loads and arithmetic
at each use site. A routine defines an ordinary RegScript instruction
sequence once. Each call names the earlier results it needs. For
example, the compiler can put a multiplication and its immediately
following modular reduction in one body when the product has only that
one consumer. The product stays in a register. The full multiply, fold
and conditional subtraction still execute. The compiler specializes
the body for its literal modulus, so only its runtime operands travel
with the call. SHA-256 and all field arithmetic use existing VM
instructions. The evaluator has no Stwo parameters.
[Compiler](compiler.py) · [Ordinary instruction lowering](../stwo.py)

The compiler reuses an earlier result when the same operation sees the
same inputs, parameters and output shape. It applies this rule separately
to the prefix and the repeated query body. Proof reads still advance the
cursor, and assertions execute in their original order. A field
subtraction formerly passed the literal `P = 2³¹ − 1` to a call that
computed `x + P`, saved the result, and called a second routine to
subtract `y`. When that sum has one consumer, the two operations now
share a routine. The addition takes `P` from its existing register.

The definition table occupies 976 bytes including its count and all 68
headers and bodies. The schedule has 31,764 call sites before the query
loop and 4,096 in its body. Eight visits give 64,532 executed calls.
Each nonliteral call operand records the change in backward result
distance since the same argument position in the same routine was last
used. The byte grammar reduces the 105,861-byte decoded program to a
13,412-byte item including its five-byte envelope. Its raw and compressed
presentations open the same TapLeaf and give the same default signature
digest.
[Opcode inventory and byte breakdown](opcodes.md) · [Reader](reader.h) · [Native replay](replay.py)

On the published 4h format, reusing results took the RegScript stream
from 16,408 to 12,335 bytes. Keeping the field subtraction in one
routine brought it to **11,732 bytes**. With the same encoder, GSR
uses **15,322 bytes** with function macros and **16,540 bytes** with
all macros inlined. Moik's proposed GSR wrapper permits the inline
form. The same experimental depth-zero P2MR transport gives 237,018 WU
for RegScript, 240,771 WU for GSR with function macros and 241,989 WU
for inline GSR.
The native timings above use the byte grammar.
[4h streams, reference decoder and spend comparison](../ladder/README.md)

Two other codecs also reduced these programs. Running
`zstd -cq -19 --single-thread --no-check` on each decoded file produced
11,521 bytes for RegScript and 16,174 for the 44,345-byte optimized GSR
macro program. Running
`xz -c --format=raw --lzma2=preset=9,dict=1MiB,lc=3,lp=0,pb=0`
gave 10,336 and 13,453 bytes. Both controls round-tripped byte-for-byte.
[RegScript compiler](compiler.py) · [GSR macro extraction](../transport/README.md#reproduce)

## Study leaf format

The study uses private leaf version `f6` and a depth-zero control byte
of `f7`. All integers below are shortest-form unsigned 32-bit LEB128
unless specified otherwise.

1. Read a definition count in `1..255`. For each definition, read one
   byte of argument count `A`, one byte of result count `R`, a body
   length, and that many bytes of ordinary RegScript. Require a
   nonempty body and `A + R <= 15`. Scan every body, including unused
   definitions and both arms of an `IF`. Reject malformed bodies,
   `SUCCESS` markers, `REPEAT` and `SIGSITE`. This version has a single
   outer repetition construct and uses the default signature site.
2. Read schedule tokens through the end of the authenticated program.
   Token `2 + i` calls zero-based routine `i`. Read its `A` operands.
   A zero operand introduces a length and up to 520 literal bytes.
   For any other operand `u`, add `unzigzag(u - 1)` to the last
   distance for this routine and argument position. The new distance
   must name an existing result, with 1 denoting the newest. Record it
   as the last distance. A literal leaves its position's distance
   unchanged. Zigzag values `0, 1, 2, 3, ...` denote
   `0, -1, +1, -2, ...`.
3. Bind arguments in order to registers `0..A-1`, run the body, and
   append copies of registers `A..A+R-1` to an immutable result tape.
   Other registers, both ordinary stacks and the stream cursor persist
   across calls. Registers start empty. Each result is at most 520 bytes.
4. Token `0` introduces a count in `1..256` and repeats the entire
   remaining nonempty schedule. Only one such loop is allowed. Each
   visit starts with the tape as it stood at loop entry and sets the
   ordinary VM ordinal to its zero-based visit number. Distance
   predictors start at zero both at program entry and on each visit.
   Within the loop, token `1` reads one direct backward distance per
   visit, validates all of them against the current tape, then appends
   a copy of the value for the current visit.

Execution succeeds only if the schedule completes, every invocation
succeeds, the input stream is exhausted and both ordinary stacks are
empty. The original raw-first P2MR authenticator runs before this
reader. The generic transport has no knowledge of routines.
[Native bridge](invoke.inc) · [Leaf integration](eval.patch) ·
[Parser and scope tests](reader_test.c)

## Memory and provisional work

The implementation reserves one result arena of
`min(4,000,000, 16 × W)` bytes, where `W` is the actual serialized
input witness size. Each result occupies its payload length plus one
four-byte end offset. Both ends of the arena are checked before every
append. A loop visit discards its local values by restoring the two
counters. This spend reserves **3,813,104 bytes** and reaches
**490,613 bytes** of occupied result storage. During execution the
105,861-byte decoded program and the ordinary VM workspace are also
resident. The earlier 16 KiB frame experiment serves a different
memory target.
[Independent occupancy calculation](reference.py) · [Earlier frame costs](../lookback/README.md#stwo-results)

Base instructions keep their existing work charges. The study adds
one unit per definition and schedule token, one per candidate for a
selection, and `ceil(length / 8)` for each argument and appended
value. Clearing the distance predictors costs one unit per eight
bytes, rounded up. The definition scan and the single transport
decode are bounded by the program-size rule. With `W = 238,319`, the
spend uses **760,176 of 953,932** available units (`656 + 4W`) with
no funding annex. These rates are provisional. This proof measures
one mix of operand widths, reference distances and hash operations
on one CPU. It cannot establish a deployment price or memory limit.

## Reproduce

Use the frozen Stwo checkout at
`a10f734e3df355d4db4c45fb9c42f25bc0b50c9c` as `$STWO`.
From its `recursive-stwo` directory run
`cargo run --locked -- differential-reference` with the pinned
toolchain to generate `build/differential.json`. For the historical
replay, run the following commands from the root of this repository
at `e93dc658`.

```sh
mkdir -p build/stwo-routines
cc -std=c11 -O2 -Iinterpreter studies/stark/routines/reader_test.c -o build/stwo-routines/test
build/stwo-routines/test
python3 -B studies/stark/routines/reference.py "$STWO"
python3 -B studies/stark/routines/replay.py "$STWO" --out build/stwo-routines/spends \
  --diagnostic "$STWO/recursive-stwo/build/differential.json"
```

The replay compiles from the frozen verifier profile, applies the
same offline grammar encoder used for GSR, and writes both serialized
transactions. The diagnostic compilation adds all 31,605 intermediate
assertions from the upstream Rust trace. The measured compilation
executes 254,569 ordinary instruction dispatches, 9,491 verifier
SHA-256 calls and 16,278 compression blocks. The native replay
also rejects changes to the proof, hints, both circuit commitments
and the encoded witness. The wrong-proof controls run with excess
funding. The complete encoded item's SHA-256 is
`40ad31f5798964bea23bacfbab2de1fb94f55b8832c84e5b274da60353113cb0`.
[Independent reference](reference.py) · [Native replay and controls](replay.py)

For matched timings, build the optimized Bitcoin checkout at
`8d5890cc87ea4fa5cf28d080e87f9c1a91232883` as `$GSR_NODE` with
its `bitcoin-util` target in `$GSR_BUILD`. Use Julian Moik's verifier
comparison at `25e9c3d67e4e99d47406d2f9e215657fa7353718` as
`$COMPARISON`. The harness rebuilds the macro script, authenticates it
against the original decoded leaf, and times both GSR presentations in
the same process as both RegScript presentations.
[Core build instructions](../README.md#native-timing-against-gsr) ·
[Optimized Bitcoin source](https://github.com/jmoik/bitcoin/commit/8d5890cc87ea4fa5cf28d080e87f9c1a91232883) ·
[Upstream comparison](https://github.com/jmoik/gsr-stark-verifier/blob/25e9c3d67e4e99d47406d2f9e215657fa7353718/regscript-comparison.md)

```sh
# Flags used on the Apple M4. Match the compiler and library of the Core build.
export CC=/opt/homebrew/opt/llvm/bin/clang
export CXX=/opt/homebrew/opt/llvm/bin/clang++
export CFLAGS='-O2 -g -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -fstack-protector-all -mbranch-protection=bti'
export CXXFLAGS="$CFLAGS"
export LDFLAGS='-L/opt/homebrew/opt/llvm/lib/c++ -Wl,-rpath,/opt/homebrew/opt/llvm/lib/c++'
python3 -B studies/stark/native_bench.py "$STWO" "$GSR_NODE" "$GSR_BUILD" \
  --macro-reference "$COMPARISON" --routines build/stwo-routines/spends \
  --gsr-p2mr --out build/stwo-routines/native.json
```

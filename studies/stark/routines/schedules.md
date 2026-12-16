# Compressing the Stwo routine call schedule

This experiment uses the ScriptNum instruction set at `e93dc658`.
A later compiler runs the same proof on the fixed-word routine leaf
(`0xf6`). [Fixed-word replay](release.md) ·
[Current declared-bank replay](../../declared-deque-results.md)

The pinned Recursive Stwo verifier fits in a **6,113-byte P2MR program
item** with 4h and a **7,740-byte item** with the native byte grammar.
Both decode to the same 65,374-byte routine program. The compiler keeps
the four-byte numerical witness reads, the original 224,896 bytes of
proof and hints, and the existing experimental routine interpreter.

| Compilation | Decoded bytes | Complete 4h stream | Grammar item | 4h spend WU |
| --- | ---: | ---: | ---: | ---: |
| Scalar baseline | 105,861 | 11,732 | 13,412 | 237,018 |
| Scalar, 4 extra predictor IDs | 104,530 | 9,951 | 11,635 | 235,237 |
| Scalar, 24 extra predictor IDs | 104,163 | 8,913 | 10,686 | 234,199 |
| Shared field routines | 63,988 | 8,476 | 10,464 | 233,762 |
| Shared field routines, 24 extra predictor IDs | 65,374 | **6,112** | **7,740** | **231,398** |

The 4h P2MR item adds one study selector byte. The grammar item includes
its five-byte header. Weights come from serialized depth-zero spends.
With the same 4h encoder, GSR takes 15,322 stream bytes and 240,771 WU
with function macros, or 16,540 bytes and 241,989 WU for the inline
script eligible for Moik's proposed wrapper. The 9,373 WU difference
from function-macro GSR comprises 9,210 program bytes and 163 bytes
of proof-item framing.
[4h comparison and wrapper eligibility](../ladder/README.md)

## Where the bytes went

The scalar program spends only 976 decoded bytes on its definition
table. Its call schedule occupies 104,885 bytes, including 63,095
bytes of references to earlier results. The high-half extraction in
M31 reduction illustrates the difference between static size and
execution cost. Replacing its five instructions with one logical
shift saved 35,048 executed instructions and 16 compressed bytes.
The scalar program defines the sequence once per distinct routine body
and executes it 8,762 times.
[Opcode and operand breakdown](opcodes.md) · [Shift and word controls](words.md)

**Separate histories for near and distant operands.** A call records
the change in distance to an earlier result since the previous use of
that routine ID and argument position. If the distances alternate
between 2 and 1,000, one history keeps recording large jumps. Give
the two patterns distinct routine IDs and each subsequent distance
change is zero. Both IDs execute identical bytes. The four-copy
compilation adds 110 bytes to the uncompressed definition table,
saves 1,781 bytes in the complete 4h stream, and executes the same
64,532 calls and 254,569 body instructions. The extra definitions
and predictor resets cost 40 units at the study rates.
[Encoder and resolved-operand check](predictors.py)

The compiler classifies a call by which operands reach farther back
than a chosen distance. Each routine keeps its most common pattern
under the original ID. Other frequent patterns get copies up to the
specified limit. The four-copy scalar row uses distance 32. With 24
copies we tried 8, 16, 32, 64 and 128. The shortest tested scalar
stream used 64 and the shortest outlined stream used 16. These are
offline choices measured on this verifier.

**Keep an extension-field product in one routine.** The compiler
recognizes straight-line field arithmetic in the source trace.
It emits the existing primitive instructions for every step, keeps
intermediates in registers or local stack slots and exports the
results needed by later calls. Four shared field bodies cover 654
static call sites. Across the whole program, this cuts static calls
from 35,860 to 20,607 and operands referencing earlier results from
59,141 to 31,373. The largest field body costs 1,001 bytes and serves
356 sites.
[Field routine compiler](outline.py) · [Spill and multi-output check](test_outline.py)

Across eight query-loop iterations, the combined changes cut executed
calls from 64,532 to 43,210 and peak result-tape occupancy from 490,613
to 380,105 bytes. Body instruction dispatches rise from 254,569 to
266,664, including spill and return handling. At the provisional rates
the combined program spends 700,488 of the 4h witness's 924,736 units.

## Native validation

| P2MR byte-grammar spend, Apple M4 | Transaction WU | Median ms, run 1 | Median ms, run 2 |
| --- | ---: | ---: | ---: |
| Scalar RegScript | 238,697 | 5.693 | 5.703 |
| Outlined RegScript, separate predictors | **233,025** | **5.642** | **5.652** |
| Optimized macro GSR | 250,067 | 12.274 | 12.263 |

Each run rotates nine batches of sixteen validations per row in one
process using Core's ARM SHA-256 backend. The timer covers raw-first
authentication, native grammar decoding, decoded-leaf authentication
and script execution from a parsed transaction and prepared context.
Both RegScript compilations take about 5.7 ms here. For 4h, the study
measures serialized size, checks both decoders, authenticates the
decoded program, and runs the native evaluator on those bytes.
End-to-end native 4h latency remains unmeasured.
[Batch timings](schedules-m4.json) · [Native timing harness](../native_bench.cpp)

For each compilation the independent Python evaluator checks all 9,491
SHA-256 preimages against the scalar transcript in order. Both
evaluators accept the original proof and reject eleven altered witnesses
and two changed circuit commitments. A separate native compilation
passes 31,605 additional intermediate assertions from the upstream Rust
trace. The combined program's SHA-256 is
`e32fcff555d613ee6b2f7cdd16bb6aa915008b7eee65fec4b2b8b382d2490633`.
Its 4h stream's SHA-256 is
`9fbe9d8f9e267ed2cef55b281f1573c884485c8781558c90ed0606352f307085`.
[Replay and controls](schedule_study.py)

## Reproduce

Use the [pinned Stwo checkout and diagnostic trace](README.md#reproduce)
and the [published 4h decoder](../ladder/README.md#reproduce). From
the root of a checkout at `e93dc658`, run the following commands.

```sh
python3 -B -m unittest studies.stark.routines.test_predictors studies.stark.routines.test_outline
python3 -B studies/stark/routines/schedule_study.py "$STWO" --out build/stwo-schedules \
  --reference-decoder build/ladder/s4h_header.py \
  --diagnostic "$STWO/recursive-stwo/build/differential.json"
```

The output contains a `results.json` report and one directory per
compilation with `program.bin`, `program.4h`, `4h-spend.hex`, and the
native raw and byte-grammar spend fixtures. For a matched timing run,
use the Core checkouts and toolchain flags from the
[native build instructions](README.md#reproduce). Link the two grammar
fixtures into a fresh benchmark directory and run the shared driver.

```sh
mkdir -p build/stwo-schedules/matched
ln -s ../scalar/encoded build/stwo-schedules/matched/scalar
ln -s ../split_outlined/encoded build/stwo-schedules/matched/encoded
python3 -B studies/stark/native_bench.py "$STWO" "$GSR_NODE" "$GSR_BUILD" \
  --routines build/stwo-schedules/matched --macro-reference "$COMPARISON" \
  --gsr-p2mr --out build/stwo-schedules/native.json
```

# 4HALF Compression on the Recursive Stwo verifier

The current RegScript verifier for this proof compresses to **5,866
bytes** in 4HALF. The earlier P2MR proposal called Julian Moik’s 4H format 4HALF
in honor of Hal Finney. The compressed stream size excludes the one-byte
P2MR selector.
[C and Python replay and matched timings](../../declared-deque-results.md)

The earlier fixed-word tape release produces **6,054 codec bytes** on this
proof. The comparisons below use the ScriptNum compiler at `e93dc658`
with the same 4HALF format. [Release compiler and proofs](../routines/release.md)

With the same 4HALF encoder, the outlined RegScript routines with separate
operand-distance predictors occupy **6,112 bytes**. RegScript saves
**9,210 bytes** against GSR with its function macros (15,322 bytes)
and **10,428 bytes** against the
inline GSR program eligible under Moik's proposed wrapper (16,540
bytes). The change is in the compiler. Both the 4HALF encoder and the
provisional RegScript work schedule are the same as for the scalar
compiler's 11,732-byte stream.
[Compiler comparison and proof replay](../routines/schedules.md)

The stream sizes below exclude the P2MR selector byte. The transport draft
specifies both the tagged presentation and the bitstream grammar.
[Historical 4HALF wire format](../4half.md#historical-wire-format)

Moik published the original 4H wire specification, a Python decoder and
a 20-byte worked example. The local encoder reproduces the example
bit-for-bit. The measurements below use our encoder and check each
stream with both the local decoder and Julian's published decoder.
Julian's measured encoder and native C decoder are described in the
gist. Its attachments contain the specification and Python decoder.
[Original 4H specification and worked example][spec] · [Published Python decoder][decoder]

## Measured streams

| Decoded program | Decoded bytes | Moik's encoder | Local encoder |
| --- | ---: | ---: | ---: |
| Stwo, outlined RegScript routines with separate predictors | 65,374 | — | **6,112** |
| Stwo, scalar RegScript routines | 105,861 | — | 11,732 |
| Stwo, inline GSR | 1,054,095 | 16,877 | **16,540** |
| Stwo, GSR function macros | 139,129 | 15,374 | **15,322** |
| Stwo, GSR with extra macros | 44,345 | — | 16,684 |
| Stwo, earlier RegScript wide loop | 882,309 | 36,358 | 35,832 |
| RISC Zero, inline GSR | 3,361,215 | 45,818 | 44,952 |
| RISC Zero, GSR function macros | 160,600 | 39,278 | 39,207 |

Sizes include the entire 4HALF stream. The original ladder lists the
earlier RegScript item at 36,359 bytes including its one-byte P2MR
selector, giving 36,358 codec bytes. Different encoders can produce
different valid streams for the same program. All eight local results
match the original decoder byte-for-byte on decompression.
[Seven baseline streams](sizes.json) · [Outlined program and stream hashes](../routines/schedules.md) · [Original ladder report](https://gist.github.com/jmoik/d78389f7c438f6136023f9db0ea765f5/216e2bc62af693e74e053cca2cd33b13a3214a5d)

Depth-zero study transactions under a common P2MR transport for 4HALF
carry the same one-byte outer selector and the original 224,896 bytes
of proof and hints. RegScript saves another 163 WU by serializing
the proof as one stream.

| Stwo program | Serialized transaction weight | RegScript saving |
| --- | ---: | ---: |
| Outlined RegScript with separate predictors | **231,398 WU** | — |
| GSR function macros | 240,771 WU | **9,373 WU** |
| Inline GSR | 241,989 WU | **10,591 WU** |

We checked the decoded TapLeaf commitments and replayed the original
proof through the native evaluators. RegScript used 700,488 of its
924,736 available work units and made 9,491 verifier SHA-256 calls.
Moik reports 0.12 ms to decode Stwo with his C implementation on an
Apple M4 Pro. Full native 4HALF spend latency remains unmeasured in this
comparison.
[Transaction construction and proof framing](../routines/README.md) · [Published decode timing][spec]

## What changed the compressed size

Each row compiles the same lifted verifier and compresses the entire
result with the default 4HALF encoder. Result sharing reuses a previously
computed value within the straight-line prefix or within one query
iteration. Proof reads and verification checks retain their order.

| RegScript compiler variant | Decoded bytes | 4HALF bytes |
| --- | ---: | ---: |
| Previous routine compiler | 172,305 | 16,408 |
| Share identical additions | 171,445 | 15,657 |
| Share identical additions and reductions | 167,983 | 12,524 |
| Share all identical pure results | 159,127 | 12,335 |
| Also keep a single-use `x + P` in the subtraction routine | **105,861** | **11,732** |

Sharing additions makes their results identical inputs to subsequent
reductions. Sharing both cuts another 3,133 compressed bytes compared
with sharing additions alone. The last row keeps the field arithmetic
in its original order. The routine reads the modulus from register 14,
adds it to `x`, and consumes the result locally. Avoiding the separate
calls, modulus literals and tape references saves 603 more compressed
bytes.

The previous compiler passed the four-byte modulus `P = 2³¹ − 1` as
a literal 6,849 times. As a separate control, using register 14 for all
of those literals took the previous program down to **131,238 decoded
bytes** and **16,204 compressed bytes**. Removing 41,067 decoded bytes
saved only 204 compressed bytes because 4HALF already encodes repeated
literal sequences cheaply.
[Result sharing and arithmetic lowering](../routines/compiler.py)

## Wire format

The stream starts with a 22-bit decoded length capped at 4,000,000
bytes. A single run-length-coded header describes complete canonical
Huffman trees with 400 literal/length symbols and 37 distance symbols.
The decoder starts with recent distances `[1, 2, 3]`. A copy symbol
encodes both its length class and whether to use a new distance or one
of the three recent slots. Only new distances consume a distance symbol.
Matches can be 3 through 65,538 bytes and can overlap their source.
Decoding ends at the declared output length, followed by zero padding
to the byte boundary and end of input.
[P2MR wire specification](../../../p2mr-program-compression.md) · [Wire implementation](wire.py) · [Wire tests](test_wire.py)

The earlier reconstruction assumed a four-byte length, an end symbol,
a 258-byte match cap and different Huffman alphabets. It encoded the
previous 172,305-byte RegScript routine program in 16,480 bytes.
The source and measurements of that experiment are preserved at
repository commit `708ac5bf`.

Our offline encoder builds length-limited Huffman trees with
package-merge. It tries up to four parses, updating symbol prices
from the preceding parse, and chooses the smallest complete stream.
Its match search keeps a single recent-distance history at each byte
offset. Equal-cost long match lengths share an interval in the
shortest-path search. An earlier search-depth sweep used the previous
172,305-byte routine program. Its lead over inline GSR was 167 bytes at
half the default depths and 122 bytes at twice the default depths. The
11,732-byte scalar and 6,112-byte outlined results use the default depths.
[Bitstream writer](wire.py) · [Offline parser](parse.cpp) · [Encoder](parse.py)

## Which GSR program is eligible

Moik's proposed wrapper requires the decoded Tapleaf 0xc2 script to
contain no macro declarations. For Stwo, the eligible GSR input is
the **1,054,095-byte inline script**. Its published 4H stream is
**16,877 bytes** and its projected Taproot spend weighs **242,357 WU**.
The 139,129-byte input retains 128 function-macro declarations. Its
published **15,374-byte** stream is a valid compression control. The
same distinction applies to RISC Zero. RegScript's routines belong to
a separate experimental leaf. Applying 4HALF to it assumes the P2MR
transport can carry 4HALF for that leaf.
[Proposed wrapper and published sizes][spec] · [RegScript routine leaf](../routines/README.md)

The wrapper charges `WRITE(N)` and 300 varops per decoded instruction
before evaluation. The inline Stwo program has 743,137 instructions,
so these charges are 7,379,472 and 222,941,100 varops. The optimized
GSR evaluator consumes another 1,085,613,484 on the original proof.
Together that is 1,315,934,056 varops, or 54.3% of the budget at the
published 242,357 WU. RegScript's work schedule uses different units.
[Proposed charges][spec] · [Optimized GSR source](https://github.com/jmoik/bitcoin/tree/8d5890cc87ea4fa5cf28d080e87f9c1a91232883)

[spec]: https://gist.github.com/jmoik/cd5afdebf111c76b868802fc37c719f4/bd9c93784f80b702fe3e52e247cece12091fdfdd
[decoder]: https://gist.githubusercontent.com/jmoik/cd5afdebf111c76b868802fc37c719f4/raw/0cbbed589f6999746f178786e2201c61d8a69dca/s4h_header.py

## Reproduce

Use Python 3 and a C++17 compiler. From the repository root, measure
any set of decoded binary programs with the commands below. The driver
builds its offline parser in a temporary directory and checks each result
with the decoder in this repository.

```sh
python3 -B -m unittest studies.stark.ladder.test_wire studies.stark.ladder.test_parse
python3 -B -m studies.stark.ladder.measure path/to/first.bin path/to/second.bin
```

For the outlined row, use the [schedule comparison](../routines/schedules.md#reproduce).
To reconstruct the other seven historical rows, set `GSR` to the checkout at
`8ce0bde7b91d6b32aefb1bedc515356b8fe41c2a` and run from this
repository's root at `e93dc658`. The compiler inputs are the frozen Stwo
profile and the fixed RISC Zero receipt and circuit. [Create the pinned checkout](../README.md#historical-measurements)

```sh
mkdir -p build/ladder
curl -fLsS https://gist.githubusercontent.com/jmoik/cd5afdebf111c76b868802fc37c719f4/raw/0cbbed589f6999746f178786e2201c61d8a69dca/s4h_header.py -o build/ladder/s4h_header.py
python3 -B studies/stark/wide_replay.py "$GSR" --out build/ladder/wide
cp build/ladder/wide/program.bin build/ladder/stwo-regscript-wide.bin
python3 -B studies/stark/routines/compiler.py "$GSR" build/ladder/stwo-regscript-routines.bin
PYTHONPATH="$GSR/risc0-succinct/tools" python3 -B - "$GSR" <<'PY'
import json
from pathlib import Path
import sys
from compress import compress, unroll
import generate as g
import reference

out = Path("build/ladder")
gsr = Path(sys.argv[1])
profile = json.loads((gsr / "recursive-stwo/profiles/bws-v1.json").read_bytes())
stwo = bytes.fromhex(profile["compiled"]["script"])
(out / "stwo-gsr-plain.bin").write_bytes(stwo)
(out / "stwo-gsr-inline.bin").write_bytes(unroll(stwo))
(out / "stwo-gsr-extra-macros.bin").write_bytes(compress(stwo)[0])

receipt = json.loads((g.ROOT / "fixtures/receipt.json").read_bytes())
gen = g.Gen(g.Statement(receipt), reference.load_circuit())
plan = gen.generate()[1]
risc0 = bytes(gen.generate(plan["accesses"], plan["pool"])[0].code)
(out / "risc0-gsr-plain.bin").write_bytes(risc0)
(out / "risc0-gsr-inline.bin").write_bytes(unroll(risc0))
PY
python3 -B -m studies.stark.ladder.measure --reference-decoder build/ladder/s4h_header.py build/ladder/*.bin
```

# Stage 4h on the Recursive Stwo verifier

With the same 4h encoder, the current RegScript routines occupy
**16,408 bytes**, and the inline GSR program eligible under Moik's
proposed wrapper occupies **16,540 bytes**. RegScript saves 132 codec
bytes. If a common transport also allows GSR's original function
macros, GSR occupies **15,322 bytes** and saves 1,086 bytes against
RegScript.

Julian Moik published the 4h wire specification, a Python decoder and
a 20-byte worked example. The local encoder reproduces the example
bit-for-bit. The measurements below use our encoder and check each
stream with both the local decoder and Julian's published decoder.
Julian's measured encoder and native C decoder are described in the
gist. Its attachments contain the specification and Python decoder.
[Pinned 4h specification and worked example][spec] · [Published Python decoder][decoder]

## Measured streams

| Decoded program | Decoded bytes | Moik's encoder | Local encoder |
| --- | ---: | ---: | ---: |
| Stwo, current RegScript routines | 172,305 | — | **16,408** |
| Stwo, inline GSR | 1,054,095 | 16,877 | **16,540** |
| Stwo, GSR function macros | 139,129 | 15,374 | **15,322** |
| Stwo, GSR with extra macros | 44,345 | — | 16,684 |
| Stwo, earlier RegScript wide loop | 882,309 | 36,358 | 35,832 |
| RISC Zero, inline GSR | 3,361,215 | 45,818 | 44,952 |
| RISC Zero, GSR function macros | 160,600 | 39,278 | 39,207 |

Sizes include the entire 4h stream. The original ladder lists the
earlier RegScript item at 36,359 bytes including its one-byte P2MR
selector, giving 36,358 codec bytes. Different encoders can produce
different valid streams for the same program. All seven local results
match the original decoder byte-for-byte on decompression.
[Input, stream and decoder hashes](sizes.json) · [Original ladder report](https://gist.github.com/jmoik/d78389f7c438f6136023f9db0ea765f5/216e2bc62af693e74e053cca2cd33b13a3214a5d)

Depth-zero P2MR study transactions with the same one-byte outer selector
and original 224,896 bytes of proof and hints serialize to **241,694 WU**
for RegScript and **241,989 WU** for inline GSR. RegScript saves another
163 WU by serializing the proof as one stream, giving a 295 WU lead.
Allowing GSR function macros would give **240,771 WU**. These weights
assume a common P2MR transport for 4h. We checked the decoded TapLeaf
commitments and replayed the original proof through the native evaluators.
RegScript used 860,824 work units and made 9,491 verifier SHA-256 calls.
Moik reports 0.12 ms to decode Stwo with his C implementation on an
Apple M4 Pro. Full native 4h spend latency remains unmeasured in this
comparison.
[Transaction construction and proof framing](../routines/README.md) · [Published decode timing][spec]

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
[Wire implementation](wire.py) · [Wire tests](test_wire.py) · [Specification][spec]

The earlier reconstruction assumed a four-byte length, an end symbol,
a 258-byte match cap and different Huffman alphabets. Its 16,480-byte
result for the RegScript routines belongs to that earlier format.
The source and measurements of that experiment are preserved at
repository commit `708ac5bf`.

Our offline encoder builds length-limited Huffman trees with
package-merge. It tries up to four parses, updating symbol prices
from the preceding parse, and chooses the smallest complete stream.
Its match search keeps a single recent-distance history at each byte
offset. Equal-cost long match lengths share an interval in the
shortest-path search. Halving the default match-search depths gives a
167-byte RegScript lead over inline GSR. Doubling them gives 122 bytes.
These results compare the tested encoder settings.
[Bitstream writer](wire.py) · [Offline parser](parse.cpp) · [Encoder](parse.py)

## Which GSR program is eligible

Moik's proposed wrapper requires the decoded Tapleaf 0xc2 script to
contain no macro declarations. For Stwo, the eligible GSR input is
the **1,054,095-byte inline script**. Its published 4h stream is
**16,877 bytes** and its projected Taproot spend weighs **242,357 WU**.
The 139,129-byte input retains 128 function-macro declarations. Its
published **15,374-byte** stream is a valid compression control. The
same distinction applies to RISC Zero. RegScript's routines belong to
a separate experimental leaf. Applying 4h to it assumes the P2MR
transport can carry 4h for that leaf.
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
builds its offline parser in a temporary directory.

```sh
python3 -B -m unittest studies.stark.ladder.test_wire studies.stark.ladder.test_parse
python3 -B -m studies.stark.ladder.measure path/to/first.bin path/to/second.bin
```

To reconstruct the table, set `GSR` to the checkout at
`8ce0bde7b91d6b32aefb1bedc515356b8fe41c2a` and run from this
repository's root. The compiler inputs are the frozen Stwo profile and
the fixed RISC Zero receipt and circuit.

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

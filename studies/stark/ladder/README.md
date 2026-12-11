# Reconstructing stage 4h

An independent reconstruction of Julian Moik's stage 4h compresses
the current Recursive Stwo **RegScript routines to 16,480 bytes** and
**GSR with its original function macros to 15,687 bytes**. GSR leads
by 793 bytes with identical encoder settings. Julian reports 15,374 bytes
for that GSR input. The exact 4h size for the current RegScript program
remains open.

All three revisions of the linked gist contain only the README. It names
the decoder, encoder and per-stage specifications. Those files were also
absent from the public histories checked for `gsr-stark-verifier` and
`gsr-tooling`. Reconstructing the design from the description requires
choices about both the wire format and the encoder. Checking compatibility
would require an original encoded stream, a complete specification or
the implementation.
[Pinned ladder report](https://gist.github.com/jmoik/d78389f7c438f6136023f9db0ea765f5/216e2bc62af693e74e053cca2cd33b13a3214a5d)

## Comparison with published sizes

Each local result includes the declared output size, Huffman header,
body, end code and padding. The counts exclude an outer codec selector.
Every reconstructed stream decoded byte-for-byte to the source. Stwo
uses the frozen verifier profile. For RISC Zero the original generator
also reproduces the report's 101,393-byte macro baseline.
[Input and stream hashes](sizes.json) · [GSR generator](https://github.com/jmoik/gsr-stark-verifier/blob/8ce0bde7b91d6b32aefb1bedc515356b8fe41c2a/risc0-succinct/tools/check_compression.py#L302-L309)

| Input | Decoded bytes | Julian's 4h stream | Reconstruction | Difference |
| --- | ---: | ---: | ---: | ---: |
| Stwo, current RegScript routines | 172,305 | — | **16,480** | — |
| Stwo, GSR function macros | 139,129 | **15,374** | **15,687** | +313 |
| Stwo, GSR inline | 1,054,095 | 16,877 | 17,931 | +1,054 |
| Stwo, GSR with extra macros | 44,345 | — | 16,831 | — |
| Stwo, earlier RegScript wide loop | 882,309 | 36,358 | 37,114 | +756 |
| RISC Zero, GSR function macros | 160,600 | 39,278 | 39,358 | +80 |
| RISC Zero, GSR inline | 3,361,215 | 45,818 | 49,529 | +3,711 |

Julian lists the earlier RegScript item at 36,359 bytes including a
one-byte P2MR selector, hence 36,358 codec bytes above. The closest and
furthest controls both come from RISC Zero, under different ways of
representing the same verifier. These deviations do not give a reliable
error bound for the current RegScript program. Halving every match-search
depth leaves GSR ahead of the routines by 804 bytes. Doubling them gives
a 799-byte lead.

The published routine spend under the earlier byte grammar uses an
18,194-byte item. Adding one selector byte to each reconstructed stream
would give a 16,481-byte RegScript item and a 15,688-byte GSR item.
Keeping the same proof bytes and depth-zero witnesses gives projected
weights of 241,766 and 241,136 WU, respectively. The 163 WU difference
in proof framing reduces the GSR lead to 630 WU. These projections assume
the corresponding transport is accepted. The measurements here cover
compression and decoding on the committed programs.
[Original executed spends and witness framing](../routines/README.md)

## What the description specifies

Stage 4h builds on a DEFLATE-like LZ77 stream. The declared output limit
is 4,000,000 bytes, earlier output is available across the entire program,
and three recent match distances receive short codes. Stage 4 changes
encoder parsing without changing the stage 3 decoder. Stage 4h replaces
the fixed header with a run-length encoding of the Huffman code lengths.
Separate blocks and instruction-aware coding appear later in the ladder.
[Ladder description and results](https://gist.github.com/jmoik/d78389f7c438f6136023f9db0ea765f5/216e2bc62af693e74e053cca2cd33b13a3214a5d)

**Wire choices made for this reconstruction**

1. A four-byte little-endian length precedes one Huffman-coded block.
   The literal/length alphabet has the 286 RFC 1951 symbols, including
   end-of-block and lengths 3 through 258. The distance alphabet has 47
   symbols. The first three refer to recent distances. The other 44
   extend the RFC distance ranges to cover the full output limit.
2. The recent-distance list starts empty. Every match moves its distance
   to the front and retains the two most recent distinct alternatives.
   A match can overlap its source. The source must begin in prior output.
3. The header describes all 333 code lengths in order. It uses the
   RFC 1951 code-length alphabet and repeat symbols 16–18. A four-bit
   field gives the number of transmitted meta-code lengths minus four.
   The three-bit meta-code lengths follow the RFC's prescribed order.
   Canonical Huffman codes are transmitted
   most-significant bit first within a least-significant-bit-first
   byte stream. Body codes have maximum length 15 and header codes 7.
4. Require well-formed Huffman trees and an end code. A single-symbol
   tree uses one bit. At end-of-block, require exactly the declared
   output length, zero residual padding bits and the end of the input.
   Reject out-of-range matches and reads of unset recent distances.

The published 219-byte fixed header for the previous stage and the
reported size ranges for 4h's headers do not uniquely determine these
choices. The decoder and a hand-built literal vector make this
reconstruction's interpretation explicit.
[Decoder and writer](wire.py) · [Wire tests](test_wire.py) · [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951)

**Encoder choices** also affect the measured sizes even with a given
wire format. The offline parser searches whole-output match chains
keyed on 3, 8, 32 and 128 bytes, with depths 48, 16, 8 and 4. At
each input position it considers a literal, its three recent distances
and all lengths from three through each discovered match length. It
retains one lowest-cost path per byte offset. Paths reaching the same
offset with different recent distances can have different future
costs, so this pruning is a heuristic. The encoder starts with fixed
prices, makes up to three further passes using the preceding parse's
Huffman widths, and keeps the smallest complete stream across passes.
[Offline parser](parse.cpp) · [Price refinement](parse.py)

## Reproduce

Use Python 3 and a C++17 compiler. From the repository root, measure
any set of decoded binary programs with the commands below. The driver
builds its offline parser in a temporary directory.

```sh
python3 -B -m unittest studies.stark.ladder.test_wire
python3 -B -m studies.stark.ladder.measure path/to/first.bin path/to/second.bin
```

To reconstruct the table, set `GSR` to the checkout at
`8ce0bde7b91d6b32aefb1bedc515356b8fe41c2a` and run from this
repository's root. The compiler inputs are the frozen Stwo profile and
the fixed RISC Zero receipt and circuit.

```sh
mkdir -p build/ladder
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
python3 -B -m studies.stark.ladder.measure build/ladder/*.bin
```

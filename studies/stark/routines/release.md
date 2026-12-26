# Recursive Stwo on the fixed-word routine leaf

The earlier fixed-word routine leaf (`0xf6`) verifies the original
224,896-byte Recursive Stwo proof and hints with a 74,720-byte program.
The raw depth-zero spend weighs **300,007 WU**. The C and Python
verifiers both check the commitment and run the program. Compressing
the same program outside the interpreter produces a **6,054-byte 4HALF
stream**. The proposed selector makes it a 6,055-byte item and the
transaction weighs **231,340 WU**. The current example
uses a different program.
[Compiler](compiler.py) · [Replay](release_replay.py) ·
[4HALF comparison](../ladder/README.md) ·
[Current example](../../declared-deque-results.md)

| Pinned Stwo verifier | Decoded program | 4h stream | External spend WU | Body dispatches | Peak result tape |
| --- | ---: | ---: | ---: | ---: | ---: |
| Previous ScriptNum ISA | 65,374 B | 6,112 B | 231,398 | 266,664 | 380,105 B |
| Fixed-word ISA | 74,720 B | **6,054 B** | **231,340** | **225,324** | 425,986 B |

On the same proof the same 4h encoder produced 15,322 bytes for GSR
function macros and 16,540 bytes for inline GSR. The corresponding
external spends weighed 240,771 and 241,989 WU. The release program
saves 9,431 WU against macro GSR, including 163 WU from carrying the
proof in one stream. [Matched GSR measurements and wrapper eligibility](../ladder/README.md#measured-streams)

The compiler retains the outlined extension-field routines, 24 additional
predictor IDs, and a distance threshold of 16. It reads numerical hints
as four bytes with `LOAD32`. All modular additions, subtractions and
multiplications use big-endian 64-bit words. A bit slice can extract the
high 31 bits of a product directly. The hash transcript still needs its
original ScriptNum and minimal unsigned little-endian encodings. The
fixed-width temporaries increase occupied result storage by 45,881 bytes.
[Word lowering](field_words.py) · [Dynamic opcode inventory](opcodes.md) · [Previous ISA and schedule](schedules.md)

The frozen proof executes 43,210 calls across 99 routine definitions.
The current meter reports **594,720 work units**. The raw witness funds
1,199,172 units. With the external presentation, the serialized witness
would fund 924,504 units. Both local and published 4h decoders recover
the committed bytes, and the replay checks program length, tape use and
execution cost against that smaller witness. Native timing covers the
authenticated raw program. The separate compressed-spend weight uses
the same proof, control block and one-byte experimental selector as the
4h GSR comparison. [Measured sizes and validation receipts](release-m4.json)

The native and Python executions independently reproduce all 9,491
verifier SHA-256 preimages in order and 16,278 SHA-256 compression blocks.
The transcript hash includes each preimage's four-byte little-endian
length and matches the archived ScriptNum verifier. Both evaluators
reject eleven altered proof streams and two altered circuit commitments
after authenticating the program.
The upstream diagnostic variant passes 31,605 additional assertions.
[Proof mutations and frozen upstream inputs](../replay.py)

Two runs on Apple M4 gave raw RegScript medians of 5.379 and 6.523 ms.
The optimized macro GSR's original Taproot presentation ran in the same
process at 12.499 and 15.441 ms respectively. Each median covers nine
rotating batches of sixteen validations, using Core's ARM SHA backend.
The difference between the two runs also affected the GSR control.
[Raw per-batch samples](release-m4.json) · [Harness](../native_bench.cpp)

## Reproduce

Set `STWO` to the upstream GSR checkout at
`a10f734e3df355d4db4c45fb9c42f25bc0b50c9c`. To generate the
optional diagnostic trace, run `cargo run --locked -- differential-reference`
in its `recursive-stwo` directory. The replay needs Python 3.10 or
later and a C++17 compiler for the offline encoder. The `0xf6` routine
leaf needs the earlier verifier. Run the replay and timing commands
from a checkout containing the matching C and Python interfaces.

```sh
git worktree add --detach build/stwo-f6 6a7337985f23d0e1b975a54a7aa93aa19fca4c2d
cd build/stwo-f6
mkdir -p build/ladder
curl -fLsS https://gist.githubusercontent.com/jmoik/cd5afdebf111c76b868802fc37c719f4/raw/0cbbed589f6999746f178786e2201c61d8a69dca/s4h_header.py -o build/ladder/s4h_header.py
make -C interpreter build/libregister.so
python3 -B studies/stark/routines/release_replay.py "$STWO" \
  --out build/stwo-live-words --reference-decoder build/ladder/s4h_header.py \
  --diagnostic "$STWO/recursive-stwo/build/differential.json"
```

Omit `--diagnostic` for a proof-only replay. To reproduce the matched
native timing, first build optimized macro GSR and export the same
compiler, hardening and linker flags used for that build. [Pinned Core
and GSR comparison build instructions](README.md#reproduce)

```sh
python3 -B studies/stark/native_bench.py "$STWO" "$GSR_NODE" "$GSR_BUILD" \
  --release build/stwo-live-words --macro-reference "$COMPARISON" \
  --out build/stwo-live-words/native.json
```

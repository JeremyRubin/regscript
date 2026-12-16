# A byte grammar for P2MR program compression

This experiment measures an encoding that uses selector `02` on the
earlier ScriptNum programs. The later fixed-word routine program
compresses to **6,054 bytes** in 4HALF and weighs **231,340 WU** as a
signed spend. [Fixed-word program and replay](../routines/release.md) ·
[Current Stwo comparison](../../declared-deque-results.md)

The ScriptNum routine experiment brings the recursive Stwo program
item to **7,740 bytes**, below the **24,619
bytes** for optimized macro GSR using this same byte grammar. Its full
spend weighs **233,025 WU**, against **250,067 WU** for GSR.
[Matched native spend comparison](../routines/schedules.md)

With Moik’s 4H format (4HALF Compression in the P2MR draft) and the same encoder, the outlined
routines use **6,112 codec bytes**, compared with 15,322 for GSR
with function macros and 16,540 for the inline GSR program eligible
under Moik's proposed wrapper.
[Reference-checked streams and spend weights](../ladder/README.md)

With the original 882,309-byte RegScript program, the recursive Stwo
verifier fits in a **43,013-byte program item**.
Its depth-zero P2MR spend weighs **268,298 WU**, 1,527 WU below the
269,825-WU macro GSR spend. Both carry the original 224,896 bytes of
proof and hints. The RegScript compiler emits the same 882,309 bytes
as the whole-leaf LZ4 experiment. All of the size improvement comes
from changing how those bytes reach the interpreter.
[Prior LZ4 results](../lookback/README.md#stwo-results) ·
[GSR comparison and spend construction][comparison]

## Wire format

After raw TapLeaf authentication misses, the study recognizes the
private tag `02`, followed by a four-byte little-endian decoded size
`D` and a bitstream. Require `1 <= D <= min(4,000,000, 16 * W)`
before allocating output. `W` counts the entire serialized input
witness. The empty program can travel raw. This tag identifies an
experiment and has no assignment in the P2MR draft.

Read a sequence of top-level terms. Bits within an octet and
multi-bit integers are most significant first.

| Prefix | Fields | Output and table update |
| --- | --- | --- |
| `10` | Eight bits | Emit the literal octet. |
| `11` | Two terms | Emit both children in order. Append the completed pair to the rule table. |
| `0` | Rule index | Emit the bytes of the indexed, previously completed rule. |

Number completed rules from zero. With `n` rules, read
`ceil(log2(n))` index bits. A reference with no rules fails. With
one rule it consumes zero index bits. An index at or above `n`
fails. A literal has height zero, a reference has the height of its
rule, and a pair has one plus its taller child's height. Allow at
most 16,384 rules and height 48. Reject truncated terms, expansion
beyond `D`, and unfinished pairs at end of output. After exactly
`D` bytes and a complete top-level term, require zero padding to the
next octet and end of item.

For example, the complete item `0211000000fe61984a9440` emits
sixteen `OP_NOP` bytes (`61`) and `OP_TRUE` (`51`). The first
three pairs define strings of 2, 4 and 8 NOPs. The next term copies
rule 2, then a literal ends the script. At Tapscript version `c0`
both presentations give TapLeaf hash
`d62b7d78a38df4687960a2deb7d7e6d43ea5408a5335dc1a81d35f7d662bde18`.

## Validation cost

A completed rule's first occurrence is a contiguous range of
already-decoded bytes. The native decoder records its start, length
and height. Every reference can therefore use one disjoint
`memcpy`, at any distance. Every output byte is written once. The
structural scan and the eight visits to the 94,899-byte query loop read
the retained program directly.

The native decoder uses `D` bytes of output. Its rule and pending-pair
arrays occupy 147,840 additional bytes on the measured build, plus
scalar state. A sequential consumer can store the two child symbols
and height for each rule and expand with a bounded stack. The
independent reference hashes the same leaf in chunks of 4,096 bytes.
The spend timing measures the retained native implementation.
[C decoder](codec.h) · [Streaming reference](stream.py)

Each literal or reference emits at least one byte. A valid binary
forest with at most `D` leaves has at most `D - 1` joins. Thus a
successful parse visits at most `2D - 1` wire terms. A failing prefix
can also have up to 48 open pairs. The common P2MR size rule bounds
total decoded output across a block at 64,000,000 bytes. The study
charges VM work against `656 + 4W` and accounts for the single
transport decode through the P2MR size rule. The older
`OP_DECOMPRESS` leaf has a different tariff. Even its decoded-byte
charge alone, `ceil(D/8) = 110,289`, exceeds this spend's 82,073
remaining VM units.
[P2MR resource limits](../../../p2mr-program-compression.md#resource-limits) ·
[Prior RegScript tariff](../lookback/compression.md#work-accounting)

A native decode into preallocated storage took a median 0.198 ms for
Stwo alone. A 250,008-byte item that emits 4,000,000 bytes almost
entirely through two-byte copies took 5.066 ms. A second shape
interleaves seven literal bytes per copy and emits 3,000,000 bytes
in 3.713 ms. Both fit the 16W bound with only the program and a
depth-zero control block. Fifteen full items of the first shape fit
under the block weight cap. Fifteen times its decode median is 76 ms
before hashing and execution. These are warm measurements of specific
valid inputs. Calibrating a deployment limit needs block validation
measurements, including cold caches and other architectures.
[Native decode benchmark](decode_bench.c)

## Native spend replay

| Spend in the same timing run on an Apple M4 | Program item | Transaction WU | Median ms per validation | Batch range ms |
| --- | ---: | ---: | ---: | ---: |
| Raw RegScript | 882,309 | 1,107,596 | 8.744 | 8.670–8.799 |
| Grammar RegScript | 43,013 | 268,298 | 9.074 | 8.986–9.387 |
| Optimized macro GSR | 44,345 | 269,825 | 12.550 | 12.309–13.865 |

The timed path starts with a parsed transaction and a preallocated VM
workspace. For the grammar item it hashes the supplied bytes, misses
the root, checks the size bounds, decodes once, hashes the decoded
leaf, scans for `SUCCESS`, and executes. The raw spend opens the same
root on its first attempt. Both perform 363,247 instruction dispatches,
9,491 SHA-256 calls inside the verifier and 990,263 units of VM work.
Their default signature digests match. Changing a proof byte causes
the otherwise authenticated spend to fail.
[Staged authenticator](auth.patch) · [Replay checks](../transport_replay.py)

All three rows ran in one executable with Core's ARM SHA backend.
Each of nine rotating batches averaged sixteen verifications. Both
interpreters used LLVM 21.1.8 with `-O2 -g` and the same fortify,
stack protector and branch protection flags.
The five GSR interpreter changes mentioned in the earlier M4 Pro
comparison are available on the author's fork. The replay consumed
the expected 1,327,381,156 varops. A second run measured 9.267 ms
for grammar RegScript and 12.652 ms for optimized GSR.
[Optimized GSR source][optimized] · [Batch timings](native-m4.json)

**Giving both VMs the transport changes the weight comparison.**
The same encoder reduces the 44,345-byte GSR macro program to 24,619
bytes. Keeping its arguments and projecting a depth-zero P2MR control
block gives `269,825 - 44,345 + 24,619 - 32 = 250,067` WU, 18,231 WU
below RegScript. Both CompactSize lengths stay three bytes. This is a
serialization projection. The executed GSR spend in the table above
uses its native Taproot rules. The later routine experiment also
serialized and executed the 250,067-WU GSR spend.
[Matched P2MR execution](../routines/README.md#matched-native-validation)

## Codec and corpus controls

| Opaque encoding of the Stwo leaf | History | Encoding bytes |
| --- | ---: | ---: |
| LZ4-HC 12, independent 64 KiB blocks | 65,535 B | 74,979 |
| LZ4-HC 12, linked 64 KiB blocks | 65,535 B | 59,191 |
| Raw DEFLATE, libdeflate 12 | 32 KiB | 49,313 |
| Zstandard 19 | 16 KiB | 40,992 |
| Zstandard 19 | 64 KiB | 36,735 |
| LZMA1, fixed zero context parameters | 4 KiB | 43,197 |
| Brotli 11 | 16 KiB less 16 B | 36,643 |

These size controls include their own framing and decoded length and
exclude an external codec selector. The grammar's 43,013 bytes
include its five-byte header. The sweep byte-compares every decoded
output. Codec history limits describe back-references. Actual
decoder workspace can also include entropy tables and other buffers.
[Reproducible sweep](../codec_frontier.py)

| Program | Decoded bytes | Grammar item bytes | Consequence |
| --- | ---: | ---: | --- |
| SHRINCS stateful RegScript | 224 | 251 | Raw is smaller. |
| SHRINCS stateless RegScript | 231 | 272 | Raw is smaller. |
| BitVM2 Assert input 0 | 4,679 | 1,867 | Draft LZ4 frames use 1,801 bytes. |
| BitVM2 Assert input 15 | 2,503 | 1,054 | Draft LZ4 frames use 1,010 bytes. |
| BitVM2 Disprove input 0, default encoder | 3,941,840 | 50,564 | At projected `W = 62,312`, fails the expansion bound. |
| Same Disprove script, encoder limited to 1,536 rules | 3,941,840 | 236,779 | At `W = 248,529`, meets the bound. |

The BitVM2 measurements use the published Tapscripts. P2MR witness
projections retain the original arguments and use a depth-zero control
block. The two Disprove encodings decode to identical bytes. The
smaller dictionary gives a 248,907-WU projected transaction without
padding. The rule limit is an offline encoder choice. A deterministic
relay encoder and its cost on diverse inputs would need separate
evaluation before selecting this format for the draft.
[SHRINCS leaves](../../../demo/vectors/shrincs_spend.json) ·
[BitVM2 Assert inputs](https://mempool.space/tx/32129c9ba93f5cf69fe135c3108f869b80b3370dbbcaf22ca33ed309cb08711f) ·
[Disprove input and extraction](../lookback/README.md#p2mr-program-encoding)

## Reproduce

Use the frozen upstream Stwo checkout at
`a10f734e3df355d4db4c45fb9c42f25bc0b50c9c` as `$STWO`. Run from
the archived RegScript repository root at `e93dc658`. The offline Re-Pair encoder combines frequent
adjacent symbols without reading instruction boundaries. It checks
its own output against the input. The default rule limit produces
the Stwo item with SHA-256
`dadd7fed3bfa699eedab874d1f23fe4a56e961be3fbfecfc2a6e5e7c78eeb25a`.
[Create the pinned checkout](../README.md#historical-measurements)

```sh
mkdir -p build/grammar
c++ -std=c++17 -O2 studies/stark/transport/grammar_encode.cpp -o build/grammar/encode
cc -std=c11 -O2 studies/stark/transport/codec_test.c -o build/grammar/codec-test
cc -std=c11 -O2 studies/stark/transport/decode_bench.c -o build/grammar/decode-bench
build/grammar/codec-test
python3 -B studies/stark/wide_replay.py "$STWO" --out build/grammar/source
build/grammar/encode build/grammar/source/program.bin build/grammar/stwo.bin
python3 -B studies/stark/transport/stream.py build/grammar/stwo.bin
build/grammar/decode-bench build/grammar/stwo.bin build/grammar/source/program.bin
python3 -B studies/stark/transport_replay.py "$STWO" build/grammar/stwo.bin --out build/grammar/spends
python3 -B studies/stark/codec_frontier.py --extra build/grammar/source/program.bin
```

The last command uses the LZ4 and Zstandard CLIs. Its optional
`--extra` rows also use Brotli, XZ and libdeflate. To encode a
Disprove script with a smaller rule table, run
`build/grammar/encode disprove.bin disprove.grammar 1536`.

For the matched timing, use the optimized Bitcoin checkout below as
`$GSR_NODE`, build its `bitcoin-util` target in `$GSR_BUILD`, and
use Julian Moik's comparison checkout at
`25e9c3d67e4e99d47406d2f9e215657fa7353718` as `$COMPARISON`.
Use a C++ compiler and standard library compatible with the Core
build. The harness checks the source revisions, the reconstructed
macro script hash, its serialized spend weight and its varops.
[Core build instructions](../README.md#native-timing-against-gsr) ·
[Optimized GSR checkout][optimized] · [Comparison checkout][comparison]

```sh
# Environment for the matched Apple Silicon build using Homebrew LLVM.
export CC=/opt/homebrew/opt/llvm/bin/clang
export CXX=/opt/homebrew/opt/llvm/bin/clang++
export CFLAGS='-O2 -g -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -fstack-protector-all -mbranch-protection=bti'
export LDFLAGS='-L/opt/homebrew/opt/llvm/lib/c++ -Wl,-rpath,/opt/homebrew/opt/llvm/lib/c++'
python3 -B studies/stark/native_bench.py "$STWO" "$GSR_NODE" "$GSR_BUILD" \
  --transport build/grammar/spends --macro-reference "$COMPARISON" \
  --out build/grammar/native.json
```

The identical-transport weight projection can be reproduced with the
comparison checkout's macro compressor and the same grammar encoder.

```sh
PYTHONPATH="$COMPARISON/risc0-succinct/tools" python3 -B - "$COMPARISON" <<'PY'
import json
from pathlib import Path
import sys
from compress import compress

profile = json.loads((Path(sys.argv[1]) / "recursive-stwo/profiles/bws-v1.json").read_bytes())
program, _ = compress(bytes.fromhex(profile["compiled"]["script"]))
Path("build/grammar/gsr-macro.bin").write_bytes(program)
PY
build/grammar/encode build/grammar/gsr-macro.bin build/grammar/gsr-macro.grammar
wc -c build/grammar/gsr-macro.bin build/grammar/gsr-macro.grammar
```

[comparison]: https://github.com/jmoik/gsr-stark-verifier/blob/25e9c3d67e4e99d47406d2f9e215657fa7353718/regscript-comparison.md
[optimized]: https://github.com/jmoik/bitcoin/commit/8d5890cc87ea4fa5cf28d080e87f9c1a91232883

# Compression across the playground

## Which language gives the smaller witness?

**RegScript had the smaller full witness in 39 of 54 paired spends.
GSR had the smaller witness in the other 15.** Starting with raw
programs and then trying each of the nine codec profiles on both
sides never changed the winner of a single pair.

The measurements use the earlier playground fixtures at `abcaa579`.
The [current SLH-DSA verifier](../../slh-dsa-sha2-128s-script.md) has a
182-byte program and an 8,205-byte depth-one witness. See the
[comparison grid](../../web/size-comparison.html) for current sizes.

Compression percentages can obscure the result. In the Winternitz
example, 4HALF cuts the GSR program from 2,130 to 380 bytes. RegScript
already expresses the same check in 97 bytes and stays raw. Including
arguments, control blocks and framing, the witnesses are **871 bytes
for GSR and 584 for RegScript**.

The languages express different operations directly. RegScript has
[`CHAIN` and `PATH`](../../register-script.md#hashing-and-merkle-paths)
for repeated hash steps and [`SIGHASH`](../../register-script.md#op-sighash)
for the transaction digest. GSR has native secp256k1 signature checks
and direct transaction field reads with `OP_TX`. GSR's 15 wins comprise
nine native signature examples, five introspection policies and the
feature tour.

### What if only GSR uses compression?

For the 28 hash-based signature examples, let GSR choose its smallest
witness separately for each spend and leave RegScript uncompressed.
**Raw RegScript was smaller in all 28.** The table shows full witness
bytes for five examples. Each codec can fall back to raw. “Smallest”
chooses among raw and all nine tested profiles after the size checks.
This measures the potential benefit of codec choice. The
[compact Zstd comparison](zstd16/README.md) uses the current draft
format on the same programs.

| Example | GSR raw | GSR smallest | RegScript raw | RegScript 4HALF | RegScript smallest |
| --- | ---: | ---: | ---: | ---: | ---: |
| Winternitz (`wots`) | 2,621 | 853 | 584 | 584 | 584 |
| SLH-DSA (`fips`) | 10,630 | 8,737 | 8,220 | 8,220 | 8,214 |
| SHRINCS (`shrincs-stateful`) | 4,386 | 1,308 | 937 | 937 | 922 |
| Compact WCT (`wct`) | 9,225 | 3,338 | 2,686 | 2,686 | 2,662 |
| Layered RING (`ring`) | 6,992 | 3,763 | 3,165 | 3,128 | 3,092 |

Across all 28 spends, the smallest GSR witness exceeded raw RegScript
by **508 bytes** at the median (range 265–834). On RegScript, choosing
the smallest witness across profiles saved another **6.5 bytes** at
the median over 4HALF with raw fallback (range 0–37). Both medians
use the difference within each spend.

The 28 pairs are the rows from `fips` through `ring`, both `fips-abs-*`
timelocks and the eight Winternitz parameter examples in the
[RegScript](playground-codecs.csv) and [GSR](gsr-codecs.csv) files.
This excludes programs with native secp256k1 checks, direct introspection
policies and the four wide-curve examples. The GSR listings still use
`OP_TX` to [construct the signature digest](../../web/equivalents/transaction.py).
GSR sizes are P2MR projections without an execution or funding check.

These results describe the tested programs. To isolate the codec
decision, [hold the program fixed and compare decoders](p2-codecs.md).

## Same 54 spends in RegScript and GSR

**Small programs usually stay raw.** Of 23 RegScript programs under
128 bytes, only `signature-site-restore` shrank with any tested profile.
DEFLATE took it from 85 to 77 bytes. All nine GSR programs under 128
bytes stayed raw. Every profile shrank all 33 GSR programs in the
1–8 KiB range.

[![Mean program savings by size for RegScript and GSR with 4HALF, Zstd and LZMA1](playground-bands.svg)](playground-bands.svg)

[See all 54 pairs with 4HALF](playground-pairs.svg) ·
[Explore all nine profiles in the guide](playground-view.html)

Each bar averages the percentage saved on each example in that size
range. A raw choice contributes zero. Each language uses its own raw
program length to place a spend.

Four GSR examples account for 74% of raw GSR bytes. All their tested
candidates exceed the [expansion limit](../../p2mr-program-compression.md#resource-limits).
For example, the 83,460-byte P-521 program compresses to a 1,075-byte
4HALF item in a 1,313-byte witness. It needs at least 5,217 witness
bytes. The comparison keeps the original arguments and takes raw for
all three P-521 examples and Finney-384. A different encoding could fit.
These four examples explain why 4HALF saves **20.6% of total GSR
program bytes** while the average example saves **51.8%**.

### Size and speed on matched examples

We matched 49 signed fixtures and five introspection fixtures by example
ID. Only `secp256k1-explicit` lacks a GSR listing. Each of these 54
pairs counts once, including repeated programs in different spends.
They contain 49 distinct RegScript programs and 46 distinct GSR scripts.

**Used** counts inputs that shrink and pass the size checks. **Saved**
averages program savings over all 54 inputs. **Enc** and **Dec** give
the median of the 54 per-input encode and decode measurements, including
candidates that stay raw. The 4HALF encoder includes Python and parser
startup. Every decoder runs natively on warm buffers.

| Profile | Reg used | GSR used | Reg saved | GSR saved | Reg enc µs | GSR enc µs | Reg dec ns | GSR dec ns |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4HALF | 10 | 41 | 2.39% | 51.79% | 4,779.4 | 12,871.5 | 2,586.5 | 4,942.5 |
| Zstd 20 | 12 | 41 | 2.90% | 52.19% | 12.9 | 455.6 | 35 | 1,917 |
| Zstd 20, 32 KiB | 12 | 41 | 2.90% | 52.19% | 12.4 | 452.5 | 35 | 1,919.5 |
| Zstd 20, 16 KiB | 12 | 41 | 2.90% | 52.19% | 12.8 | 449.4 | 35 | 1,921.5 |
| LZMA1, 192 KiB | 25 | 41 | 5.16% | 53.52% | 44.8 | 128.3 | 3,841.5 | 9,819.5 |
| LZMA1, 16 KiB | 25 | 41 | 4.82% | 53.38% | 23.0 | 94.8 | 3,882.5 | 9,835 |
| Brotli 11 | 11 | 39 | 2.84% | 51.75% | 689.6 | 1,218.7 | 154 | 4,225 |
| DEFLATE 12 | 14 | 41 | 3.40% | 52.92% | 27.4 | 149.1 | 1,821 | 2,590 |
| LZ4-HC 12 | 12 | 41 | 2.67% | 50.18% | 2.6 | 17.3 | 6.5 | 165 |

The [GSR sizes](gsr-codecs.csv) cover every available listing, including
the local hashlock, scan vectors and both delegation inputs. That gives
74 playground entries, 75 input rows and 54 distinct scripts in the
[GSR timing file](gsr-timings.csv). The driver assembles the generated
macro listings into bytecode, checks each codec round trip, and verifies
raw and 4HALF lengths against the site's witness layouts. The GSR rows
project P2MR sizes with the expansion check. They do not establish GSR
execution, funding or eligibility under a different wrapper.

## RegScript across all 55 signed spends

Adding `secp256k1-explicit` gives the full RegScript set. These
50 signed examples and five transaction introspection examples have
10,253 raw program bytes in 122,733 bytes of serialized witnesses. The
median program is 193 bytes. Each row tries one profile independently
on every input and keeps raw unless the encoded item is strictly smaller
and the spend still fits its limits. **Used** counts compressed inputs.
**Used decode** sums decode time for just those inputs.

The last three columns compare codecs on the **same 55 programs**.
They include candidates that would stay raw. The per-item times average
the individual medians. Throughput divides 10,253 decoded bytes by the
sum of decode times, in decimal MB/s. The 4HALF encoder includes Python
and parser process startup. All decoders run natively.

| Profile | Used of 55 | Program items B | Witnesses B | Saved B | Used decode µs | Encode µs/item | Decode ns/item | Decode MB/s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Raw | 0 | 10,253 | 122,733 | 0 | — | — | — | — |
| 4HALF | 11 | 9,696 | 122,174 | 559 | 40.17 | 5,092.9 | 2,578.0 | 72.3 |
| Zstd 20 | 13 | 9,565 | 122,041 | 692 | 11.74 | 14.6 | 310.9 | 599.5 |
| Zstd 20, 32 KiB | 13 | 9,565 | 122,041 | 692 | 11.69 | 14.8 | 309.5 | 602.2 |
| Zstd 20, 16 KiB | 13 | 9,565 | 122,041 | 692 | 11.65 | 14.7 | 309.3 | 602.6 |
| LZMA1, 192 KiB | 26 | 9,232 | 121,708 | 1,025 | 134.97 | 45.9 | 3,745.3 | 49.8 |
| LZMA1, 16 KiB | 26 | 9,275 | 121,751 | 982 | 134.96 | 22.0 | 3,762.1 | 49.6 |
| Brotli 11 | 12 | 9,565 | 122,041 | 692 | 28.48 | 724.4 | 684.8 | 272.2 |
| DEFLATE 12 | 15 | 9,510 | 121,986 | 747 | 30.87 | 28.8 | 1,562.5 | 119.3 |
| LZ4-HC 12 | 13 | 9,627 | 122,103 | 630 | 0.16 | 2.8 | 7.3 | 25,505.0 |

Zstd 20 averaged 311 ns to decode an item, compared with 2,578 ns for
4HALF. The difference narrows if we count only the nine inputs that
every profile shrank. On those inputs Zstd 20 averaged 856 ns and
4HALF averaged 3,491 ns. LZ4-HC was fastest on both sets. These are
warm calls on tiny buffers.

Choosing the smallest item among all nine profiles would save just
29 more witness bytes than LZMA1 with a 192 KiB dictionary alone.
The savings are concentrated. The three examples with explicit curve
parameters account for 305 of the 559 witness bytes saved by 4HALF.
LZ4-HC ties or beats every other profile on each of those three.
In `finney384-explicit`, 4HALF shrinks the item from 358 to 206 bytes.
Its CompactSize prefix also drops from three bytes to one, saving
154 bytes in a 493-byte witness. By contrast, all five Lightning
examples and all eight Winternitz parameter examples stay raw with
every profile.

LZMA1 saves 9.96% of the program bytes and 0.84% of the witness bytes
with its 192 KiB dictionary. The 16 KiB profile gives up 43 bytes.
The three Zstd settings give identical sizes on every item here.
The [larger programs](p2-codecs.md#plain-calls) distinguish their windows.

## All playground examples in the original catalog

The [per-input CSV](playground-codecs.csv) covers all 75 entries in the
[playground catalog](../../web/wasm/make_fixture.py). The 55 spends above
supply all the savings in the original catalog. The other examples include a local hashlock,
18 scan vectors and one delegation transaction. The transaction reveals
two separate leaves, so the CSV has **76 rows**. It includes the two
accepted, nine reserved and seven intentionally rejected scan vectors
as byte strings. Local and scan sizes use the playground's 33-byte
control block. The delegation rows use their actual input witnesses.

Each codec column in the CSV is the candidate size before choosing raw.
**Forced** sums that column. **Chosen** keeps raw where appropriate.
Five rows repeat an earlier program in a different context. The
distinct column counts only the first occurrence. The timing columns
use all 76 inputs, including the repeats, before choosing raw.

| Profile | Forced B, 76 inputs | Chosen B, 76 inputs | Chosen B, 71 distinct | Encode µs/item | Decode ns/item | Decode MB/s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Raw | 10,440 | 10,440 | 9,758 | — | — | — |
| 4HALF | 11,467 | 9,883 | 9,201 | 4,566.2 | 2,139.3 | 64.2 |
| Zstd 20 | 10,359 | 9,752 | 9,070 | 10.7 | 234.3 | 586.3 |
| Zstd 20, 32 KiB | 10,359 | 9,752 | 9,070 | 10.8 | 233.4 | 588.4 |
| Zstd 20, 16 KiB | 10,359 | 9,752 | 9,070 | 10.8 | 233.4 | 588.7 |
| LZMA1, 192 KiB | 10,082 | 9,419 | 8,743 | 43.5 | 2,812.2 | 48.8 |
| LZMA1, 16 KiB | 10,146 | 9,462 | 8,784 | 22.2 | 2,831.2 | 48.5 |
| Brotli 11 | 10,254 | 9,752 | 9,070 | 567.0 | 538.0 | 255.3 |
| DEFLATE 12 | 10,182 | 9,697 | 9,015 | 25.2 | 1,309.3 | 104.9 |
| LZ4-HC 12 | 10,158 | 9,814 | 9,132 | 3.4 | 6.6 | 20,963.9 |

## Reproduce

At revision `abcaa579`, use Python, Node.js, a C++17 compiler and the
development libraries for the [tested codec versions](p2-codecs.md#how-the-streams-were-checked).
From the repository root, run

```sh
python3 -B web/wasm/make_fixture.py build/play-fixtures
c++ -O2 -std=c++17 -Wall -Wextra -Werror -Istudies/stark/ladder \
  studies/stark/playground_codecs.cpp studies/stark/ladder/four_h.cpp \
  $(pkg-config --cflags --libs libzstd liblzma libbrotlienc libbrotlidec libdeflate liblz4) \
  -o build/playground_codecs
python3 -B studies/stark/playground_codecs.py build/play-fixtures
diff -u studies/stark/playground-codecs.csv build/playground-codecs.csv
```

To reproduce the GSR inputs, follow the [site build instructions](../../web/README.md#build-and-preview)
to set up `simc` for the equivalent listings. Then run

```sh
python3 -B web/wasm/make_fixture.py build/comparison/wasm
python3 -B web/equivalents/build.py build/comparison
python3 -B studies/stark/playground_codecs.py --gsr build/comparison/wasm
diff -u studies/stark/gsr-codecs.csv build/gsr-codecs.csv
```

The [chart renderer](playground-charts.mjs) reads the four checked-in CSV
files. Run `node studies/stark/playground-charts.mjs` from the repository
root to regenerate the SVGs in `build/`. Open `build/playground-view.html`
directly to switch profiles, compare full witnesses, change the size
ordering or filter by name. This copy works offline.

The [driver](playground_codecs.py) uses the browser assembler for the
local hashlock and the historical relay encoder for 4HALF. Each program is
encoded independently with the same profiles as the
[batched Stwo program](p2-codecs.md#batched-calls). Every compressed
item includes a selector. The 4HALF and Zstd streams carry their decoded
length. The other profiles add three bytes for it. These measurements retain the
original framing for each profile.

The [native benchmark](playground_codecs.cpp) checks each decoded program
byte for byte. The driver checks raw witness sizes and budgets against
the 55 replay receipts, accounts for CompactSize changes and checks
the expansion bound and compute reservation at each smaller size.
All smaller RegScript candidates passed those checks. Sizes for alternative
codecs are projections.

The [per-program timings](playground-timings.csv) give median encode
and decode nanoseconds for each of the 71 distinct programs. For repeated
inputs, use the program named in `duplicate_of` in the size CSV. The
driver writes fresh timings to `build/playground-timings.csv`. Only the
size CSV should match byte for byte.

Measurements used an Apple M4 running macOS 15.7.3 with Apple Clang 16.
Encoding used nine calls after one warmup. The Python 4HALF encoder
starts the compiled parser up to four times per call. The other encoders
use native libraries in process. Decoding used 15 batches of 256 calls
after eight warmups. Each batch time is divided by 256. The native
benchmark reused input and output buffers and measured profiles in a
fixed order. Setup and teardown are included. Compilation, benchmark
file I/O, byte comparisons, authentication and VM execution are excluded.
These short, warm runs give little information about worst-case time,
memory requirements or throughput on large streams.

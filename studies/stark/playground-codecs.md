# Compression across the playground

Across 55 signed spends, **raw was smallest on 29**. With raw available,
4HALF saved 559 witness bytes and LZMA1 with a 192 KiB dictionary saved
1,025. Choosing the smallest item from all nine profiles for each input
would save just 29 more bytes than that LZMA1 profile alone.

The largest program here is 598 bytes. All fit under the 128 KiB
threshold. These examples measure how often compression pays for its
headers. The [Recursive Stwo comparison](p2-codecs.md) tests larger
programs, including one that needs a page schedule.

## Signed spends

The 50 signed examples and five transaction introspection examples have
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

## All playground examples

The [per-input CSV](playground-codecs.csv) covers all 75 entries in the
[playground catalog](../../web/wasm/make_fixture.py). The 55 spends above
supply all the savings. The other examples include a local hashlock,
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

Use Python, Node.js, a C++17 compiler and the development libraries for
the [tested codec versions](p2-codecs.md#how-the-streams-were-checked).
From the repository root, run

```sh
python3 -B web/wasm/make_fixture.py build/play-fixtures
c++ -O2 -std=c++17 -Wall -Wextra -Werror -Ip2mr-program-compression \
  studies/stark/playground_codecs.cpp p2mr-program-compression/four_h.cpp \
  $(pkg-config --cflags --libs libzstd liblzma libbrotlienc libbrotlidec libdeflate liblz4) \
  -o build/playground_codecs
python3 -B studies/stark/playground_codecs.py build/play-fixtures
diff -u studies/stark/playground-codecs.csv build/playground-codecs.csv
```

The [driver](playground_codecs.py) uses the browser assembler for the
local hashlock and the draft relay encoder for 4HALF. Each program is
encoded independently with the same profiles as the
[batched Stwo program](p2-codecs.md#batched-calls). Every compressed
item includes a selector. The 4HALF and Zstd streams carry their decoded
length. The other profiles add three bytes for it. Only 4HALF has a
draft assignment for this size range.

The [native benchmark](playground_codecs.cpp) checks each decoded program
byte for byte. The driver checks raw witness sizes and budgets against
the 55 replay receipts, accounts for CompactSize changes and checks
the expansion bound and compute reservation at each smaller size.
All smaller candidates passed those checks. Sizes for alternative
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

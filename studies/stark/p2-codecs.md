# Comparing codecs under the P2 page limit

This study used the earlier instruction encoding. See the [packed replay](zstd16/README.md#packed-stwo-replay) for current sizes.

Zstandard level 20 reduced the plain-call program item by **2,551 bytes**
and took **71 µs** to decode on the test machine, compared with **150 µs**
for 4HALF. That saves 13.4% of the item and 1.05% of the full witness.
Most of the witness is the same 224,896 bytes of proof and hints in
every row. On the smaller batched program the saving falls to 78 bytes,
or 0.034% of the full witness.

These are two [Recursive Stwo programs](deque_replay.py) for one proof.
The batched program groups routine invocations in
[`BATCH` instructions](../../register-script.md#batched-calls) and
encodes bank positions as changes from a cursor. The plain version
spells out argument loads and calls. Both layouts precede compression.
For much smaller programs, see [all playground examples](playground-codecs.md).

This study compares codecs under the earlier 4HALF framing. See
[compact Zstd](zstd16/README.md) for measurements with the
[current draft format](../../p2mr-program-compression.md#compressed-program-format). Each stream has its own history requirements.

## Choosing a consensus decoder

For either program, **Zstd 20 with its default window produced a smaller
item and decoded it faster than 4HALF**. LZ4 decoded fastest but added
14,949 bytes to the plain-call witness relative to 4HALF. LZMA1 with
a 192 KiB dictionary saved the most on that witness, 6,603 bytes
(2.71%), and took 426 µs to decode. The best balance depends on how
much validation time a byte saved is worth.

The original 4HALF and 4HALF-P2 candidates share the same
[inner decoder](ladder/four_h.cpp).
It uses bounded Huffman tables and processes at most 437 metadata
symbols on a successful decode. The [wire proof](../../lean/RegScript/FourHWire.lean)
shows that accepted streams produce exactly the declared output length
with at most one payload command per output byte. A separate
[page placement proof](../../register-script.md#when-does-a-forward-schedule-exist)
addresses whether the required reads fit.

With a 16 KiB window the plain-call case leaves three page slots free,
saves 1,313 bytes over 4HALF and takes 72.7 µs with stock libzstd.
The same window costs 314 extra bytes on the batched program.

The [compact Zstd decoder](zstd16/README.md) uses the whole output
as history when the program fits in 128 KiB. That lets the batched
verifier use one block. Its 5,786-byte item saves 85 bytes over
4HALF and took 20.0 µs to decode. Plain calls keep a 16 KiB window
and the 35-byte schedule. The compact item saves 1,322 bytes over
4HALF-P2 and took 90.1 µs to decode directly into scheduled pages.
Both paths use 9 KiB of caller scratch in addition to stack and output.
The [Lean proofs](zstd16/README.md#what-lean-proves) connect the
compressed payload to the sequence trace, work bounds and output
bytes. Differential tests compare the C and Lean decoders.

## Plain calls

The 224,222-byte program spans 110 pages. Each item adds 40 bytes to
the stream for the outer selector, three-byte length, 35-byte schedule
and inner selector. The VM alone needs 54 pages. **History** counts
the peak for the decoder alone. **Combined** includes VM reads at their
actual positions during the same forward pass. The two peaks need
not occur together. The limit is 64 slots of 2 KiB each.

| Codec | Stream B | Item B | Witness B | History | Combined | Encode ms | Decode µs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4HALF | 18,930 | 18,970 | 243,877 | 19 | 63 | 378.2 | 150.3 |
| Zstd 20 | 16,379 | 16,419 | 241,326 | 22 | 64 | 46.6 | 71.0 |
| Zstd 20, 32 KiB | 17,546 | 17,586 | 242,493 | 11 | 63 | 31.9 | 67.0 |
| Zstd 20, 16 KiB | 17,617 | 17,657 | 242,564 | 8 | 61 | 29.5 | 72.7 |
| LZMA1, 192 KiB | 12,327 | 12,367 | 237,274 | 17 | 64 | 26.2 | 426.3 |
| LZMA1, 16 KiB | 12,955 | 12,995 | 237,902 | 9 | 62 | 25.4 | 448.0 |
| Brotli 11, 16 KiB | 15,463 | 15,503 | 240,410 | ≤9 | ≤62 | 150.4 | 136.8 |
| DEFLATE 11 | 22,733 | 22,773 | 247,680 | 11 | 64 | 16.5 | 71.8 |
| LZ4-HC 12, repaired | 33,879 | 33,919 | 258,826 | 19 | 64 | — | 16.4 |

A smaller window can help a spend fit. Zstd 20 with a 16 KiB window
costs 1,238 bytes more than its default window and leaves three slots
free at peak. The default window fits here exactly. Even a very similar
parse can fail. Zstd 19 with its default window needed 65 slots.
The [capacity proof](../../register-script.md#when-does-a-forward-schedule-exist)
applies to the particular stream and execution.

## Batched calls

The 107,297-byte program fits in 53 pages and needs no schedule.
Every item includes a selector. 4HALF and the tested Zstd frames carry
the decoded size. The other four formats add a three-byte size before
the stream so a validator can check expansion before allocation.

| Codec | Stream B | Item B | Witness B | Encode ms | Decode µs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4HALF | 5,870 | 5,871 | 230,778 | 289.4 | 50.1 |
| Zstd 20 | 5,792 | 5,793 | 230,700 | 14.3 | 15.5 |
| Zstd 20, 32 KiB | 6,084 | 6,085 | 230,992 | 9.8 | 20.6 |
| Zstd 20, 16 KiB | 6,184 | 6,185 | 231,092 | 8.3 | 24.6 |
| LZMA1, 192 KiB | 5,459 | 5,463 | 230,370 | 10.3 | 155.1 |
| LZMA1, 16 KiB | 5,611 | 5,615 | 230,522 | 10.4 | 160.4 |
| Brotli 11, 256 KiB | 5,542 | 5,546 | 230,453 | 56.0 | 62.2 |
| DEFLATE 12 | 6,710 | 6,714 | 231,621 | 14.4 | 22.1 |
| LZ4-HC 12 | 8,724 | 8,728 | 233,635 | 1.9 | 4.5 |

## How the streams were checked

Every stream decoded byte-for-byte to the original program. For each
page we recorded the latest output page that reads it during expansion.
We combined those values with the [execution trace](page-scheduling.md)
and replayed the VM at the projected physical size. All rows met
the expansion limit and reproduced the original work, dispatch and hash
counts. Plain calls spent 709,312 ticks and batched calls spent 720,814.

* **4HALF** used the [relay parser](ladder/parse.py) and
  [match checker](../../demo/page_schedule.py). Its stream size excludes
  the `04` selector.
* **Zstandard 1.5.7** used level 20 with the default window or
  `ZSTD_c_windowLog` set to 15 or 14. We recorded `ZSTD_generateSequences`
  matches and recompressed with explicit block boundaries. The selected
  frames matched ordinary `ZSTD_compress2` output byte-for-byte.
* **Raw LZMA1, liblzma 5.8.3** used preset 9 extreme and `lp=pb=0`.
  The 192 KiB dictionary used `lc=0` and the 16 KiB one used `lc=1`.
  We counted copies, previous-byte reads and matched literal lookups.
  The profiles change both context and dictionary size.
* **Brotli 1.2.0** used generic mode at quality 11. We retained the
  full preceding window at each arrival. This gives sufficient upper
  bounds. A larger window might fit with an exact trace. Any use of
  the built-in dictionary needs separate storage.
* **Raw DEFLATE, libdeflate 1.25** used level 11 for plain calls and
  12 for batched calls. We followed the actual length and distance
  pairs. Level 12 on plain calls saved 28 bytes but needed 65 slots.
* **LZ4 1.10.0** used one HC level 12 block. We checked the offsets in
  each sequence. The stock plain-call block occupied 33,874 bytes and
  needed 65 slots. Redirecting seven matches and replacing one eight-byte
  match with literals released page 61 in time. This added five bytes.
  The stock encode took 7.4 ms. We omit the repaired encode time.

## Timing and evidence

Measurements used one thread on an Apple M4 running macOS 15.7.3.
The native harness used Apple Clang 16 with `-O2`. Decode times are
medians of 27 batches of 96 calls after 32 warmups. Each batch rotated
the order. We reused a contiguous output buffer and checked decoded
bytes outside the timed loop. Decoder setup is included. Page checks,
authentication and VM execution are separate. The encoder column
reports medians of nine runs after one warmup, excluding the search
over settings and schedule construction. The [4HALF encoder](ladder/parse.py)
runs Python and starts a compiled parser up to four times. The other
encoders call native libraries from Python. These timings compare
the tested implementations.

The [measurement file](p2-codecs.csv) includes stream SHA256 digests,
decode timing percentiles and one byte per page in `history_last_hex`.
Byte `p` is the inclusive last output page needing page `p` for decoding.
For these two programs all indices fit in a byte. The recorded histories
are study inputs. They never appear in the proposed witness.

From the repository root, set `$STWO` to the
[pinned GSR checkout](README.md#reproduce) and run

```sh
python3 -B studies/stark/check_codec_pages.py "$STWO"
```

The [checker](check_codec_pages.py) now uses the [packed program histories](packed-codecs.csv).
It recompiles both programs, verifies
their digests, combines the recorded histories with fresh VM reads,
packs the schedules and verifies the receipts and size accounting.
It takes decoder histories and timings as measurements. It does not
extract those histories again or time the codecs.

To compare the default Zstd and 192 KiB LZMA1 stream digests with
the historical CSV, use the corresponding historical `program.bin` as `$PROGRAM`.

```sh
zstd -qc --single-thread --ultra -20 --no-check "$PROGRAM" | shasum -a 256
xz -c --format=raw --lzma1=preset=9e,dict=192KiB,lc=0,lp=0,pb=0 "$PROGRAM" | shasum -a 256
```

## What remains open

The slot count covers decoded program pages only. A stock library can
require contiguous history, entropy tables, dictionaries and temporary
storage. In particular, the default Zstd frame declares a window as
large as the program. Its observed matches fit the page limit.
The tables above use contiguous buffers. The restricted decoder tests
scattered reads for the 16 KiB profile. We still need a comparable
4HALF-P2 timing and evidence about how often a reproducible relay
encoder can find a stream that fits the spend's page budget.

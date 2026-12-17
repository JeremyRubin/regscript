# Choosing a page size for Recursive Stwo

This study keeps the historical 4HALF parse for comparison. The
[compact Zstd replay](zstd16/README.md) uses the same page size
and needs 61 slots instead of 63.

The plain-call verifier has 224,222 decoded bytes. On the pinned proof,
[4HALF-P2](4half.md#4half-p2) takes **18,970 bytes**
including the four-byte outer header, 35 bytes of replacement choices
and one 18,931-byte tagged 4HALF item. The historical F16 experiment
compressed independent 16 KiB frames and took 21,483 bytes with its
offset table. Keeping the whole stream saves 2,513 bytes (11.7%).
The smaller batched verifier already fits in 128 KiB and uses a
5,871-byte tagged 4HALF item.

## What has to stay live?

Each page arrives once. Keep it through the last page that copies
any of its bytes in a compression match and through the furthest page
reached when the VM reads it. Count both endpoints. The maximum overlap
gives the minimum number of slots required for this stream and spend.
FIFO must also retain all intervening pages. For example, execution
still needs page 0 after reaching page 109 at 2 KiB granularity.

| Page bytes | Pages | Peak live KiB | FIFO KiB | Replacement bytes with 128 KiB |
| ---: | ---: | ---: | ---: | ---: |
| 512 | 438 | 119 | 218 | 182 |
| 1,024 | 219 | 122 | 218 | 80 |
| 2,048 | 110 | 126 | 220 | 35 |
| 4,096 | 55 | 132 | 220 | Does not fit |
| 8,192 | 28 | 152 | 224 | Does not fit |
| 16,384 | 14 | 176 | 224 | Does not fit |

The 2 KiB page gives the shortest schedule among the tested widths
that fit the 128 KiB pool. At peak, 63 pages must coexist in 64 slots.
After filling them in order, the encoder names one expired slot to
reuse at each of the remaining 46 arrivals. Six bits per choice
round up to 35 bytes. Storing each page's lifetime as an unsigned
LEB128 value took 110 bytes. ZigZag differences between consecutive
expiry pages took 111 bytes, or 61 after tagged 4HALF compression.

The peak figures count full slots, including a short final page.
Reclaiming dead 64-byte prefixes of older pages would reduce the
2 KiB peak from 129,024 to 125,248 bytes assuming perfect packing.
No two aligned pages were identical at any of the tested widths.
The measurements exclude metadata, decoder tables and VM memory.
They describe one execution and one parse. Another witness or match
sequence can change the required lifetimes.

## What independent frames bought

The earlier F16 experiment could restart at any frame. It priced
reloads using eight slots in least-recently-used order. The
[GoodDecode proof](../../lean/RegScript/GoodDecode.lean) explains
when every repeated read hits. Right after a read of A, A is first.
Each distinct other frame seen before the next A moves ahead of A
exactly once. Repeated reads of B only reorder the frames already
ahead. Seven distinct frames leave A eighth. An eighth evicts A.

The 2 KiB schedule can keep an early routine through an arbitrarily
long gap in the stream by reusing other slots. It cannot bring an
evicted page back. Its [capacity test](../../register-script.md#when-does-a-forward-schedule-exist)
counts the pages still needed at each arrival, including match sources.

## Reproduce

Use the [pinned upstream fixture](README.md#reproduce) as `$STWO` and
the [published decoder](ladder/README.md#reproduce). From the repository
root run the [plain-call replay](deque_replay.py) and the
[page comparison](page_scheduling.py).

```sh
make -C interpreter build/libregister.so
python3 -B studies/stark/deque_replay.py "$STWO" --plain-calls \
  --library interpreter/build/libregister.so \
  --reference-decoder build/ladder/s4h_header.py --out build/replay-plain
python3 -B studies/stark/page_scheduling.py "$STWO" build/replay-plain/program.bin
```

The comparison verifies the scheduled spend with the reference VM.
It groups 64-byte reads into candidate page widths and checks the
2 KiB result against the [reference planner](../../demo/page_schedule.py).

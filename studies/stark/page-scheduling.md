# Choosing a page size for Recursive Stwo

This study applies the historical 4HALF codec to the current Stwo programs.
At 2 KiB per page the plain-call program needs 55 slots with 4HALF
and 52 in the [compact Zstd replay](zstd16/README.md).

The plain-call verifier has 190,626 decoded bytes. On the pinned proof,
[4HALF-P2](4half.md#4half-p2) takes **19,058 bytes**
including the four-byte outer header, 23 bytes of replacement choices
and one 19,031-byte tagged 4HALF item. The historical F16 format
compresses independent 16 KiB frames and takes 21,387 bytes with its
offset table. Keeping the whole stream saves 2,329 bytes (10.9%).
The smaller batched verifier already fits in 128 KiB and uses a
5,912-byte tagged 4HALF item.

## What has to stay live?

Each page arrives once. Keep it through the last page that copies
any of its bytes in a compression match and through the furthest page
reached when the VM reads it. Count both endpoints. The maximum overlap
gives the minimum number of slots required for this stream and spend.
FIFO must also retain all intervening pages. For example, execution
still needs page 0 after reaching page 93 at 2 KiB granularity.

| Page bytes | Pages | Peak live KiB | FIFO KiB | Replacement bytes with 128 KiB |
| ---: | ---: | ---: | ---: | ---: |
| 512 | 373 | 101 | 185.5 | 117 |
| 1,024 | 187 | 105 | 186 | 52 |
| 2,048 | 94 | 110 | 188 | 23 |
| 4,096 | 47 | 116 | 188 | 10 |
| 8,192 | 24 | 136 | 192 | Does not fit |
| 16,384 | 12 | 160 | 192 | Does not fit |

For this program 4 KiB gives the shortest schedule among tested widths
that fit the 128 KiB pool. The draft uses 2 KiB pages, which keep
6 KiB less live at peak. After filling 64 slots in order, the encoder
names one expired slot to reuse at each of the remaining 30 arrivals.
Six bits per choice round up to 23 bytes. Storing each page's lifetime
as an unsigned LEB128 value took 94 bytes. ZigZag differences between
consecutive expiry pages took 95 bytes, or 58 after tagged 4HALF compression.

The peak figures count full slots, including a short final page.
Reclaiming dead 64-byte prefixes of older pages would reduce the
2 KiB peak from 112,640 to 107,648 bytes assuming perfect packing.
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

Use the [pinned upstream fixture](README.md#reproduce) as `$STWO`.
The [current replay](deque_replay.py) produces the decoded program.
The [page comparison](page_scheduling.py) then applies the historical
4HALF encoder to those bytes.

```sh
make -C interpreter build/libregister.so
python3 -B studies/stark/deque_replay.py "$STWO" --plain-calls \
  --library interpreter/build/libregister.so \
  --out build/replay-plain
python3 -B studies/stark/page_scheduling.py "$STWO" build/replay-plain/program.bin
```

The comparison verifies the scheduled spend with the reference VM.
It groups 64-byte reads into candidate page widths and checks the
2 KiB result against the [reference planner](../../demo/page_schedule.py).

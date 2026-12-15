# Finney-384 compiled for circular histories

The declared-bank leaf supports bounded stacks and rings with the same
instructions. On the signed four-root, 16-bit fused-ring spend, a
62,000-CU declaration in the committed program funds **244,706 ticks**
against the physical ForHALF witness. The program is 87,891 bytes decoded,
2,488 bytes as a ForHALF stream and **2,489 bytes as a transmitted item**.
The 46,470-byte witness and 584-byte bank allocation fit under the
release limits. The C and Python VMs agree on the receipt and reject
three changes to the signature scalar or Merkle siblings.
[Signed transaction](../../demo/vectors/finney_4h.tx) · [Release replay](deque_replay.py)

The original fused-ring program had no declaration. Its ForHALF item was
also 2,489 bytes and its compact witness contributed 46,634 CU, short
of the 244,705 ticks used. Its 131,871-byte raw witness contributes
132,035 CU and passes. To reproduce the new funded transaction, run

```sh
make -C interpreter native
python3 -B studies/finney-ring/deque_replay.py --window-bits 16 \
    --roots blocks --layout fused --contribution 62000 \
    --library interpreter/build/libregister_native.so --out /tmp/finney-4h.tx
cmp /tmp/finney-4h.tx demo/vectors/finney_4h.tx
```

The following measurements cover the preceding experimental formats.
[Declared-bank comparison and historical timings](../declared-deque-results.md#finney-384)

Compiling the multiplier directly for rings reverses the earlier Finney
timing result. With the same 16-bit windows and an immediate check of
each Merkle root, the bounded-stack program fits in **2,482 bytes under
ForHALF**. Explicit ring instructions take **2,492 bytes**. Letting arithmetic
read a ring operand directly brings that to **2,486 bytes**, uses **584
bytes of storage payload versus 800**, and cuts warm verification time
by **7.5–8.8%** in two paired native runs on an Apple M4. The witness
stream stays at 43,940 bytes. All wire sizes below exclude the external
transport tag. [Machine-readable results and batch samples](m4.json)

## What the original lowering cost

The previous 3,244-byte encoding ran the stack-oriented multiplier and
carried a separate stream of operands for all 44,500 executed storage
accesses. A compiler control could assign each static instruction a
bank and express its read distance as a function of the enclosing loop
indices. That brought the unrolled leaf down to 2,809 bytes. With the
chord shared and Merkle roots supplied as routine arguments, the best
tested static routing control reached 2,680 bytes versus 2,604 for a
matching bounded-stack schedule. [Earlier encoding](../finney_circular_buffers.py)

The direct lowering removes work from the multiplication itself. The
old row loop moved five intermediate words from the alternate stack
back onto the main stack to prepare the next row. A six-slot ring keeps
those accumulator words in order as the loop advances. A separate
six-slot ring initially holds difference limbs. Each row reads its
oldest limb and overwrites that slot with one finished product word.
The temporary difference digits and the subsequent column corrections
also have disjoint lifetimes and share a single 25-word bank.
[Ring arithmetic](arithmetic.py)

Both compilers keep live point coordinates in registers throughout the
three field relations. Both consume the signature windows by extracting
the low digit of the 96-byte challenge-and-scalar word, then shifting it
with a zero-extending SLICE. Successive windows use identical instructions.
The bounded version uses ordinary arithmetic and stack opcodes with declared
stack limits. The direct versions add width-checked ring writes and
age-indexed reads with loop-relative addressing. The fused version also
allows an arithmetic source selector to name a ring slot. The ForHALF encoder
and decoder are common to all cases. [Matched compilers](compare.py)

## Wire size and storage

| Window-root treatment | Bounded stacks, ForHALF | Explicit rings, ForHALF | Fused rings, ForHALF | Stack / ring payload |
| --- | ---: | ---: | ---: | ---: |
| Literal at each window | 2,511 B | 2,524 B | 2,521 B | 702 / 488 B |
| Four literals per block, each checked at its window | 2,482 B | 2,492 B | 2,486 B | 800 / 584 B |
| One ordered commitment | 868 B | 888 B | 881 B | 800 / 584 B |

Four-root blocks keep the proof checks in their original order. At each
window PATH reconstructs the same root and compares it with the matching
32-byte slice of a public literal. That version dispatches 145,768
instructions with bounded stacks, 141,210 with explicit rings and 134,154
with fused ring operands. All three perform 827 hashes and 1,660 SHA-256
compression blocks. Payload counts cover the declared storage, including
the bounded stacks' length footers. The register file, descriptors,
cursors, decoded program and shared VM state are outside that figure.

The ordered commitment is an independent compiler optimization. Start
with an empty byte string and compute `h = SHA256(h || root)` for each
of the 48 regular windows in order. Compare the last digest to a single
embedded 32-byte constant. The offset tree still has its own immediate
root check. This binds the same fixed sequence under SHA-256 collision
resistance, adds 48 hashes and 95 compression blocks, and permits a bad
early sibling to reach the last window before rejection. The smaller
program size comes from removing 48 high-entropy literals. The fixed
count, order and 32-byte root widths are part of this construction.

Independent 8-bit-window replays also signed and verified all nine
combinations. The four-root programs measured 4,062 / 4,075 / 4,073
bytes and the ordered-commitment programs measured 860 / 880 / 874,
in the same stack, explicit-ring and fused-ring order.

## Native verification

| Input and roots | Explicit rings, paired wall change vs stacks | Fused rings, paired wall change vs stacks |
| --- | ---: | ---: |
| Decoded, literal per window | −6.1% / −5.5% | −9.4% / −7.9% |
| ForHALF, literal per window | −5.9% / −6.8% | −8.1% / −8.9% |
| ForHALF, four literals per block | −6.7% / −4.8% | −8.8% / −7.5% |
| ForHALF, one ordered commitment | −5.8% / −5.2% | −8.8% / −9.1% |

Each pair of percentages comes from two processes with reversed case order.
Each process measured 90 rotating batches of four verifications per layout
using the same native binary, SHA backend, hot inputs and workspace.
For four-root blocks, median elapsed times in the first run were 3.417,
3.203 and 3.106 ms. The second run gave 3.156, 3.006 and 2.918 ms.
Paired thread CPU changes agreed with the wall-clock results. Each
candidate was freshly signed against its own program bytes. The native
runner checked authentication, sighash, final counters and rejection of
a changed signature, Merkle sibling and program.

The compressed timer includes the ForHALF decode, then authenticates and runs
the recovered raw program with its raw-input work allowance. The
historical per-input tariff required additional funding for
all nine compact spends. For example, the 881-byte program uses 233,322
work units and the tagged compact witness supplies 180,108. The quoted
ForHALF sizes measure program bytes, and the quoted times measure CPU.

To compile, sign and replay the candidates from the repository root, run

```sh
python3 -B studies/finney-ring/compare.py --window-bits 16 --verify
python3 -B studies/finney-ring/compare.py --window-bits 8 --verify
```

The source compiler deterministically derives public tables from the fixture
key. Rebuilding 16-bit Merkle openings for each distinct signature takes
longer than verification. The timing data records the program digest,
proof-stream digest, dispatch count, work and budget for each signed leaf.

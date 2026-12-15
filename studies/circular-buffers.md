# Circular buffers across the RegScript examples

These measurements use the prototype and fixtures at `b5947f6d`.
For the current declared-bank format, see the [Stwo replay](stark/deque_replay.py)
and [Finney replay](finney-ring/deque_replay.py).

The release Stwo verifier saves 598 bytes under ForHALF with fixed circular
buffers for routine results. The Finney-384 arithmetic verifier adds 616
bytes under ForHALF when its stack accesses carry explicit history operands.
The existing instruction bytes already contain enough information to use
one ring on 22 playground paths. FIPS 205 keeps its 199-byte program,
original TapLeaf and signatures. [Per-example measurements](circular-buffers.csv)

## Routine results

Both Stwo runs used the same 224,896-byte proof, the same compiler
heuristic and the same external ForHALF encoder. The compiler groups return
values by width and separates long-lived results at a threshold of 6,144.
Each routine's operands identify earlier writes in the relevant bank.
The validator reads the declarations before execution and checks the width,
capacity and availability of each reference.

| Stwo program | Decoded bytes, release → rings | ForHALF bytes, release → rings | Occupied tape → declared arena |
| --- | ---: | ---: | ---: |
| Release verifier, 43,210 calls | 74,720 → 86,284 | 6,054 → **5,456** | 425,986 → **117,911 B** |
| With 31,605 extra assertions, 89,456 calls | 515,717 → 541,821 | 259,201 → **259,186** | 464,366 → **124,191 B** |

The release measurement includes 114,103 bytes for the 11 banks, 3,132
bytes of body scratch and 676 bytes of cursors and distance predictors.
The diagnostic program uses 17 banks. The release column counts occupied
result payload and offsets. Both columns exclude registers, immutable
program data and general interpreter state. Each candidate reproduced the
original 9,491 SHA-256 preimages and 16,278 compression blocks. Each
rejected all 11 altered proof streams and both incorrect circuit
commitments. [Release baseline](stark/routines/release.md) ·
[Proof controls](stark/routines/release_replay.py)

The SHA-256 digests of the two encoded ForHALF streams are
`5c57e5a9bda3ff0a1c8cccda8cee11676ce5343e4755bb4eaeb8087fd6ec662f`
for the release verifier and
`4a0d265d532edf311d85d460403375f1a942b4f71d717946a1d63de1a84e32d7`
for the diagnostic verifier. Both the local and published ForHALF decoders
recovered the respective candidate programs. The separately published GSR
Stwo and RISC Zero programs execute in the GSR interpreter. [ForHALF ladder](stark/ladder/README.md)

The generic routine format grew on all ten small routine controls. Five
255-byte returns went from 50 to 59 bytes under ForHALF. Their bank used
1,275 bytes of payload and eight bytes of cursors, compared with 1,295
bytes on the released tape. A value passed on the ordinary stack between
two calls went from 45 to 49 bytes under ForHALF after assigning it a spare
register. The two-signature routine takes literal keys and returns zero
values. Keeping its current encoding costs 90 raw bytes. Forcing the
generic declaration costs 95. [Routine controls](../demo/test_register_routines.py) ·
[Signed routine](../web/wasm/policy_samples.py)

## Flat programs

The playground has 70 entries. The storage replay covers its 47 signed
paths, five introspection spends and the local hashlock. The 16 structural
scan examples and the separate delegation transaction ran through their
existing WebAssembly checks. Counts below are per spending path, so both
branches of a shared leaf appear. [Example catalog](../web/wasm/make_fixture.py) ·
[WebAssembly controls](../web/wasm/test.mjs)

| Playground paths | Count | Measured behavior |
| --- | ---: | --- |
| No stack storage or routine results | 22 | Existing bytecode and execution counts match. This includes Lightning, vaults, counters, curve selection and the two-signature routine. |
| One fixed-width result history | 22 | The checker derived dimensions from the program for every path. All replayed with their original commitments. An explicit declaration adds two raw bytes and one to three bytes under ForHALF. |
| Existing body needs indexed access, an alternate stack or older groups | 9 | All replayed with bounded stacks. Declaring dimensions adds two to four raw bytes and one to nine bytes under ForHALF. |

The analyzer checks both arms of every conditional and accounts for counted
repeats. It recognizes fixed-width writes when each group consumes all
pending results and the program ends with none pending. The latest writes
then supply exactly the original group, including across wraparound. FIPS
writes 259 times into 35 slots of 16 bytes. The WOTS and delayed Schnorr
branches share one leaf with 26 slots of 16 bytes. Its Schnorr path writes
zero of them. Inferring the layout preserves both branches' original
bytes. [Static analyzer](flat_history_layout.py) · [Replay](circular_buffers.py)

Three examples show why consumption matters.

- **Winternitz code trees.** All five WCT programs keep five forest roots
  while newer endpoint groups are produced and consumed. A separate
  five-slot ring preserves those roots. For radix 128 the two-ring
  encoding changes 219 to 224 raw bytes and 224 to 230 bytes under ForHALF.
  It reserves 384 bytes. One bounded stack uses 304 bytes and encodes to
  221 raw or 226 under ForHALF. Across the five programs the second ring
  adds 80 payload bytes over the observed peak live stack.
- **Layered RING.** This signature application mixes 2-, 5- and 16-byte
  values, executes 18 indexed reads and uses its alternate stack. The
  fixed-stride stack layout reserves 736 bytes against 512 bytes of peak
  live payload. The program grows from 590 to 594 raw bytes and from
  553 to 562 under ForHALF. Stateful SHRINCS uses eight destructive reads.
  Guarded Yukon moves 12 values to its alternate stack and back.
- **WOTS plus two of three cosigners.** Three destructive reads pop
  32-byte keys after the WOTS endpoint group. Packing the keys in one
  96-byte constant and indexing them by loop ordinal saves four raw bytes
  on today's ISA. With the explicit two-byte ring declaration the whole
  policy goes from 246 to 244 raw bytes and stays at 287 under ForHALF.
  Fresh signatures over the changed leaf accepted all three valid signer
  pairs and rejected the five other masks.

The extended hash corpus covers 28 signed paths and profiles, including
an archived indexed FIPS leaf and three historical RING profiles. Seventeen
ran with a single inferred ring, five WCT paths ran with two rings, and
all eleven paths requiring more than one simple history also ran with
bounded stacks. In the separate set of 15 experimental FIPS routine
variants, six bodies accept one history and nine use bounded stacks.
The nine execute 231 or 245 destructive reads while lowering Merkle folds.
These are overlapping controls on the same signature schemes.
[Hash routine study](hash-routines.md) · [Historical fixtures](../demo/vectors/studies/)

## Finney-384 arithmetic

These measurements keep the original stack-oriented compiler. A later
compiler targets rings directly and improves the bounded-stack compiler
as a matching control. With individually checked roots grouped four at
a time, the fused ring version takes 2,486 bytes under ForHALF versus 2,482
for bounded stacks and verifies 7.5–8.8% faster on an Apple M4.
[Direct compilation and timing](finney-ring/README.md)

The original 16-bit-window verifier makes 6,174 indexed main-stack reads, 7,938
top removals and 11,225 alternate-stack pops. One alternate value is
needed after 10,996 newer alternate writes. Keeping that history in
uniform 48-byte slots takes 527,856 bytes for that stack alone. Separating
widths and lifetimes brings the six-ring payload down to 2,360 bytes.
Explicit bank and distance operands then dominate the wire difference.

| Window | Original ForHALF | Six explicit histories | Two bounded stacks | Histories / stacks storage |
| --- | ---: | ---: | ---: | ---: |
| 16 bits, published spend | 2,628 B | 3,244 B | 2,633 B | 2,360 / 1,240 B |
| 8 bits, freshly signed control | 4,377 B | 5,151 B | 4,382 B | 2,360 / 1,337 B |

The bounded main stack has 24 eight-byte slots. The alternate stack
stores each value followed by its two-byte length, so a pop discovers
its length at the cursor. The 16-bit case needs 1,048 bytes for that
alternate stack, including lengths. The table counts storage before
cursors and ordinary VM state. Finney's deepest main-stack peek is 11
slots down, and every removal on either stack takes the top value. Both
bounded stacks therefore have constant-time addressing on this verifier.
Each layout was signed for its own
committed bytes and rejected an altered signature and an altered Merkle
opening. The 16-bit programs each executed 147,718 instructions and
827 hashes. [Signed layout replay](finney_circular_buffers.py)

## Interpretation and reproduction

Circular buffers give constant-time slot addressing and reuse storage
when values expire. The release routine tape also provides constant-time
lookups using end offsets. Copying a value still depends on its length,
and hashing a group still processes its inputs. The measurements support
using declared histories for Stwo, inferring flat histories when possible,
and retaining bounded LIFO access for stack-oriented programs.
On the Apple M4, native release-proof verification including ForHALF is 5.8%
slower with rings. On Finney, bounded stacks beat the six histories
that consume an explicit routing stream. Direct ring arithmetic reverses
that timing result. [Finney compiler comparison](finney-ring/README.md)
[Native runtime measurements](circular-buffers-runtime.md) ·
[Release result lookup](../interpreter/routines.inc)

The CSV reports actual ForHALF stream lengths before any transport tag.
`candidate_raw` and `candidate_4h` include storage declarations when
storage is used, under an experimental externally selected mode.
`inferred_history` identifies cases also verified on the original
signed bytes at zero wire cost. The catalog replay preserves the original
signing digest for comparisons of explicit declarations. Separate signing
controls covered all seven mixed policy paths and both Finney window
sizes. Positive-path storage peaks measure the listed witnesses. The
static analyzer independently checks the inferred layouts across
control flow.

Use the archived example generators at `b5947f6d` to reproduce the published comparison. The commands require Python, Node.js and a C++17 compiler.

```sh
git worktree add --detach /tmp/regscript-circular-baseline b5947f6d
cd /tmp/regscript-circular-baseline
python3 -B studies/circular_buffers.py > /tmp/regscript-circular-buffers.csv
diff -u studies/circular-buffers.csv /tmp/regscript-circular-buffers.csv
PYTHONPATH=demo:studies python3 -B -m unittest studies/test_flat_history_layout.py
python3 -B studies/finney_circular_buffers.py --window-bits 8 16
```

# Field work in the signed SQIsign benchmark

The two-dimensional response chain and terminal split account for
**110,024 of 165,716 base-field multiplications (66.4%)** on the signed
fixture. Building the challenge curve and recovering the response bases
each take about 28,000. Speeding up only the challenge calculation leaves
the largest group of products in the verifier intact.
[Signed fixture](rv_fixture/spend.json) ·
[Verification stages](https://github.com/SQISign/the-sqisign/blob/6d017708db403bf83977fa70770fc4f7f9e9ff21/src/verification/ref/lvlx/verify.c)

| Verifier phase | Fp mul | Fp square | Fp add | Fp sub | Fp² mul | Fp² square |
|---|---:|---:|---:|---:|---:|---:|
| Decode | 5 | 0 | 0 | 0 | 0 | 0 |
| Matrix and curve checks | 20 | 0 | 2 | 0 | 0 | 0 |
| Challenge curve | 27,687 | 973 | 28,817 | 31,541 | 6,717 | 3,711 |
| Response bases | 27,955 | 1,294 | 26,726 | 29,223 | 5,935 | 3,422 |
| Two-dimensional chain and splitting | 110,024 | 652 | 140,436 | 142,374 | 22,318 | 19,896 |
| Final challenge hash | 25 | 326 | 3 | 3 | 1 | 0 |
| **Total** | **165,716** | **3,245** | **195,984** | **203,141** | **34,971** | **27,029** |

The base-field columns count the innermost modular routines, including
calls from inversions, square roots and Fp² arithmetic. The extension-field
columns count a separate level in the same call tree. For example, many Fp²
squares call two base-field multiplications. The script also counts 35,979
Fp² additions, 35,598 Fp² subtractions, four inversions and three square
roots on this fixture.

## Evaluating arithmetic schedules

For a direct port following this verifier's calls, the four base-field
terms alone cost
`165716 M + 3245 S + 195984 A + 203141 D` ticks, with per-operation
costs for multiplication, squaring, addition and subtraction. With the
six-limb reference schoolbook schedule, accounting for just 97 ticks per
product and six per addition or subtraction yields **18,469,202 ticks**
before squaring, bank access or modular reduction.
[Six-limb derivation](cost.md#direct-port-work-estimate)

If a new schedule could perform every addition and subtraction in six
ticks, products and squares together could average at most **80.52 ticks**
within a 16-million-tick block even if all other work were free. As a
scale comparison, budgeting 1,906 ticks per product and square would
consume **322,039,666 ticks** for those terms alone. That price is the
highest observed *standalone Montgomery benchmark* cost over 80 inputs.
It includes the per-example scan and I/O. A port with shared routines,
different state representation or dedicated squaring should measure
its own incremental costs. [Montgomery product benchmark](field_mul.py)

Alternatively, at the Fp² layer the four basic operations contribute
`34971 M2 + 27029 S2 + 35979 A2 + 35598 D2`. They could average at most
**119.78 ticks** each if given the entire block. This estimate leaves out
inversions, square roots, all other field operations, point/basis and
control work, and SHAKE256. These are budget thresholds for the measured
call sequence. Only an end-to-end VM receipt measures an entire leaf.
[Complete RegScript receipt](cost.md#complete-signed-spend)

## Work floor for the six-limb theta point maps

In this signed verification the upstream caller invokes `theta_isogeny_eval`
**16 times on the ordinary domain and 1,554 times on the dual domain**.
The profiler counts each call site's domain argument and checks the sum
against the independent callee entry counter.

The fixed inner instructions in the column-product six-limb schedule for those
1,570 evaluations alone cost at least **17,763,064 ticks**. Every image
uses four Fp² squares and four Fp² multiplies. The ordinary image uses
one Hadamard transform and the dual image uses two. Each square lowers to
two base products and three sums or differences. Each Fp² multiplication
uses three products and five sums or differences. Each Hadamard adds
sixteen component sums or differences. This makes **20 products per
image**, plus **48 or 64 linear operations** respectively.
[Point map](theta.py) · [Field schedule](kummer.py)

The table shows instructions that run for every input in these routines.
Counting just those instructions gives a lower bound we can apply to
every point-map call.

| Executed portion of one scalar field routine | Ticks |
|---|---:|
| Product terms across 11 columns. Each of 36 limb products and 6 reduction terms pays 3 for MUL with one eight-byte bank source and 2 for an eight-byte SLICE. The first term in each column uses one ADD and each other term uses two. | `42 × (3 + 2) + 11 + 31 × 2 = 283` |
| Eleven column endings in the product. Each executes an eight-byte SLICE (2), ADD (1), word AND (3) and eight-byte BWRITE (2). | `11 × 8 = 88` |
| Limb arithmetic in either linear routine. Each of six limbs executes two eight-byte slices and two ADD or SUB instructions. Each of the five low limbs also executes a carry or borrow SLICE and a word AND. | `6 × 6 + 5 × 5 = 61` |

This charges 371 ticks per base product and 61 per linear operation.
Each ordinary image therefore costs at least 10,348 ticks and each dual
image at least 11,324. The total is `16 × 10348 + 1554 × 11324`. It
excludes loading and decoding operands, calls and batches, conditional
correction, result checks, program scans, and every other verifier
operation. The lower bound applies to this six-limb translation. A
different multiplication routine or point-map schedule needs its own count.
[Six-limb instruction generator](field_fast.py) · [VM work accounting](../../register-script.md#work-accounting)

The fast six-limb schedule gives a second bound for the same canonical
point maps. After loading the right operand and before final correction,
its row product executes 70 eight-byte slices, 83 additions, 42 word
multiplies with 18 inline bank operands, six JOIN_BITS and six eight-byte
constants. This costs `70×2 + 83 + 42×2 + 18 + 6 + 6×2 = 343` ticks.
Changing the five low-limb masks in the linear routine to slices reduces
its counted core to 56 ticks. Early borrow termination changes only the
correction, which both bounds omit. The measured call counts therefore give
**16,382,744 ticks** for this row schedule:
`16 × (20×343 + 48×56) + 1554 × (20×343 + 64×56)`.
This accounting assumes canonical base-field outputs between operations.
[Row product and linear routines](field_fast.py)

## Reproduce

Use the pinned NIST v3 checkout, CMake, a 64-bit Clang toolchain and its
matching llvm-profdata. Set `CLANG` or `LLVM_PROFDATA` to override their
executable names. The script exports a temporary clean source tree and
writes separate LLVM function profiles at the verification stage boundaries.

```sh
python3 demo/sqisign/native_profile.py build/the-sqisign
```

Pass `--ladder build/challenge-ladder.json` to also capture the challenge's
three-point ladder in a second verification. The coordinate fields use
the upstream 82-byte Fp² encoding and the 16-byte challenge coefficient
uses little-endian order. Capturing the vector separately keeps its field
encoding calls outside the measurement.

## Translated ladder inside the signed spend

The complete RV64IM translation spends **262,033,460 ticks** on the
challenge's three-point ladder, including all field routines it calls.
The VM dispatches 140,962,433 instructions in this interval. It visits
the bit-loop body 384 times. The first 128 loop iterations use
**87,303,449 ticks** and 46,963,270 dispatches. That second interval runs
from the first loop-body entry to iteration 129 and excludes the
function prologue, initial point copies, and epilogue. The 16-byte
challenge has 256 high zero bits when expanded into the reference
routine's six 64-bit scalar words.

These boundaries use guest PC 0x5d24 at ladder entry, 0x5de0 at each
bit-loop body entry, and 0xac84 as the return address. The first snapshot
includes the dispatcher CALL for the ladder entry block. The last is
taken as soon as the translated return installs the caller's continuation,
before any of that block runs. The measurements include dispatcher,
guest-memory and loop overhead during the selected interval. The full
replay still consumes 4,072,609,971 ticks across 2,200,453,208 dispatches
and accepts the original signed transaction digest.

```sh
python3 demo/sqisign/native_profile_rv.py
```

The profiler checks the decoded program's SHA-256 digest before applying
its PC mapping. The reference ELF used for that mapping has SHA-256
`6f826b5fbfe1256b47a594516b7b72d7efcb5cbdf18c71bc2a9601408ce579de`.
[RV64IM build](rv_image.py) · [Metered signed benchmark](benchmark.py)

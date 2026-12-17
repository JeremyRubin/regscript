# Base-field operations in the SQIsign theta schedule

On one dual-domain SQIsign point map, a native six-limb product would
beat the stock `BATCH` schedule below **418 ticks per multiplication**.
That leaves a separate allowance to move operands and results at the
illustrative price below. The benchmark moves selected field operations
to C and keeps the batch calls, witness reads, bank writes, and output
checks. All four coordinates match known-answer test zero.

From the repository root with a C99 compiler, run
`PYTHONPATH=demo python3 demo/sqisign/theta_isa.py`.

The prototype uses fixed registers r0 and r1 and returns its result in r0.
The default layout gives each operand and result eleven 30-bit digits in four-byte big-endian
slots, most significant first. The C implementation rejects a set padding
bit or a representative outside [0,p), for p = 3·2³²⁴ − 1. Its operations
return the canonical representative of a·b·R⁻¹, a+b or a−b modulo p, with
R = 2³³⁰. The product uses a bounded schoolbook convolution and Montgomery
reduction. All three modes use the same Montgomery representation across
the native/VM boundary, including the multiplication-only run.

| Domain and operations in C | Program raw / tagged B | VM ticks | Digit I/O ticks | Native arithmetic calls (mul / add / sub) |
|---|---:|---:|---:|---:|
| Ordinary, stock | 1,070 / 471 | 59,178 | 0 | 0 / 0 / 0 |
| Ordinary, mul | 847 / 351 | 22,050 | 660 | 20 / 0 / 0 |
| Ordinary, mul/add/sub | 505 / 206 | 1,886 | 2,244 | 20 / 24 / 24 |
| Dual, stock | 1,158 / 493 | 66,756 | 0 | 0 / 0 / 0 |
| Dual, mul | 935 / 364 | 29,625 | 660 | 20 / 0 / 0 |
| Dual, mul/add/sub | 593 / 224 | 2,265 | 2,772 | 20 / 32 / 32 |

The example prices data movement at one tick per four bytes. With eleven
digits, each C call moves enough data to cost 33 ticks. To estimate total
work, add the VM and data movement ticks, then multiply each C operation’s
call count by its price and add those costs. A price for arithmetic must
cover both input checks and the calculation. The VM ticks include the
program and directory charges, bank reads and writes, and operations that
still run in the interpreter. The experiment uses three-byte encodings
that the regular VM reads as a `VERIFY` on a zero string, which fails.

These measurements cover individual point-image evaluations. They assume the
inverse dual null coordinates have already been derived by the preceding
isogeny construction. [Reference theta implementation](https://github.com/SQISign/the-sqisign/blob/6d017708db403bf83977fa70770fc4f7f9e9ff21/src/hd/ref/lvlx/theta_isogenies.c)

## Six-limb comparison

Pass `--limbs 6` to repeat the comparison with the faster stock six-limb
field routines. Each field element occupies 48 bytes, comprising six
55-bit digits in eight-byte slots. The C kernel operates directly on these
digits with 128-bit accumulators. The radix product remains R = 2³³⁰.
The same I/O price per byte gives 36 ticks per native call.

| Domain and operations in C | Program raw / tagged B | VM ticks | Operand I/O ticks | Native arithmetic calls (mul / add / sub) |
|---|---:|---:|---:|---:|
| Ordinary, stock | 2,101 / 663 | 15,335 | 0 | 0 / 0 / 0 |
| Ordinary, mul | 1,037 / 406 | 6,322 | 720 | 20 / 0 / 0 |
| Ordinary, mul/add/sub | 504 / 205 | 1,885 | 2,448 | 20 / 24 / 24 |
| Dual, stock | 2,189 / 682 | 17,359 | 0 | 0 / 0 / 0 |
| Dual, mul | 1,125 / 419 | 8,279 | 720 | 20 / 0 / 0 |
| Dual, mul/add/sub | 592 / 223 | 2,264 | 3,024 | 20 / 32 / 32 |

For the dual-domain mul-only row, a native product breaks even against the
stock schedule at (17,359 − 8,279 − 720) / 20 = 418 additional ticks per
product. Pricing the native operation in practice requires CPU calibration.

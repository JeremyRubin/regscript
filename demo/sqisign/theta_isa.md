# Base-field operations in the SQIsign theta schedule

Run `PYTHONPATH=demo python3 demo/sqisign/theta_isa.py` from the repository
root with a C99 compiler. The benchmark applies the same genus-two point map
and compares all four extension-field coordinates to the reference KAT 0
image. In all runs the VM executes the same BATCH schedule, operand reads,
bank writes and output checks. Scalar routines are the only substitution.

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

The illustrative I/O tariff charges one tick for every four bytes read
or written, 33 per invocation in the eleven-digit layout. Total modeled work adds both tick columns
and the three native call counts multiplied by their respective arithmetic
tariffs. Those tariffs would have to cover canonicality checks and modular
arithmetic. VM ticks already include instruction dispatch, directory and
decoded program charges, bank traffic and all scalar operations still in
the VM. The three-byte candidate encodings exist only in the experiment.
Their stock meaning is a failing VERIFY on a zero string.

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

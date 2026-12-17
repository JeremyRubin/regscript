# Redundant Montgomery digits in the theta point-image map

Deferring carries saves **1,294 ticks** on the measured dual-domain image
and adds 286 tagged program bytes. Even with that change, the bound
below puts the point maps alone above the block budget for the signed
fixture’s call counts. Both programs authenticate the reference KAT 0
image for the same point and coefficients.

| Domain | Six-limb BATCH schedule | Raw B | Tagged 4HALF B | Ticks |
|---|---|---:|---:|---:|
| Ordinary | Fast canonical | 2,217 | 730 | 12,994 |
| Ordinary | Lazy, fused Hadamard | 2,816 | 996 | 12,488 |
| Dual | Fast canonical | 2,305 | 749 | 14,550 |
| Dual | Lazy, fused Hadamard | 2,905 | 1,035 | 13,256 |

## Representation

Let B = 2⁵⁵, D = 3·2⁴⁹ and p = D·B⁵ − 1. A level-L field value uses six
big-endian 64-bit slots and represents the sum of its digits times their
respective powers of B. Each digit lies between zero and L times the
corresponding digit of p. Inputs from the preceding verifier stages
must be canonical Montgomery residues. The assembly generator tracks
bounds at compile time.

Addition adds corresponding digits. To subtract a level-L operand, add
L times each digit of p before subtracting. Both operations preserve
congruence modulo p and assign the result the sum of the two operand
levels. The butterfly computes all four signed sums together. Adding
2L times the digits of p to its first input keeps all four sums unsigned,
where L bounds every input. The output level is at most 6L. Calls feed
these digits directly to the row multiplier.

Multiplication accepts level 18 at most. Multiplying the carried left
digit by 512 puts its shifted low 55 bits in the low product word and
its carry in the high word. Because 18p < B⁶, the final left carry is
zero. The unshifted right digits may exceed B. The canonical row
multiplier bounds each accumulator by fourteen 55-bit partials; replacing
a normalized right operand by a level-18 operand bounds their sum by
252B, below 2⁶⁴. The Montgomery cancellations are unchanged and the
unreduced result is below p + (18p)²/B⁶ < 17p.

For top digit h, subtract q·p by subtracting qD from h and adding q
to the low digit, where q = floor(h/D). The generator calculates q
as floor(171·floor(h/2⁴⁹)/512), exact over the possible range. A
low-digit overflow propagates up to the top and can require one more
subtraction. The multiplier permits p as a representation of zero.
The output routine carries and canonically reduces all eight scalar
results before checking them.

## Work floor on the signed verification schedule

Each image makes 20 product calls, 16 lazy sums, 16 lazy differences
and two (ordinary) or four (dual) scalar butterflies. The canonical row
core costs 343 fixed ticks. Replacing six JOIN_BITS with six ADD and six
bank-sourced MUL raises that count to 361. The right-operand loads add
18 ticks, the result JOIN costs 9 and writing 48 bytes to b3 costs 7.
This gives at least 395 ticks per product before charging conditional
correction. A lazy sum costs 46 ticks and a difference 52. Each fixed
butterfly costs 260 ticks; every operand width and iteration count in
that routine is fixed. Together these give 9,988 and 10,508 ticks per
image respectively, excluding the final canonical reductions, BATCH
overhead, program scan, and harness. The signed profile's 16 ordinary
and 1,554 dual images alone therefore require at least **16,489,240
ticks** under this particular schedule.
[Canonical row-core count and signed call counts](native_profile.md#work-floor-for-the-six-limb-theta-point-maps)

```sh
PYTHONPATH=demo python3 demo/sqisign/theta_lazy.py
PYTHONPATH=demo python3 demo/sqisign/theta_lazy_check.py
```

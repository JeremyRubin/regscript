# Six-limb SQIsign field multiplication

Keeping a six-limb product row in registers brought standalone
SQIsign multiplication down to **536–563 ticks**, compared with
755–822 for the cursor `BATCH` routine. Its tagged program grew from
255 to 383 bytes.

Given inputs in `[0, p)`, the routines return `a*b/R` modulo the field
prime `p`, with `R = 2^330` and the result also in `[0, p)`. The six-limb
version stores each operand in 48 bytes. The routine takes operands in
`r0` and `r1` and returns the result in `r0`. The product preserves `r14`.
Addition and subtraction preserve `r12` through `r14` and use no banks.
The batch version puts its calls in main. Each standalone timing includes
the bank directory, operand reads, and result check.

| Product implementation | Raw program bytes | Tagged 4HALF bytes | Observed ticks |
|---|---:|---:|---:|
| 11 limbs, nested REPEAT | 251 | 221 | up to 1,906 |
| 6 limbs, cursor BATCH | 441 | 255 | 755–822 |
| 6 limbs, unrolled column routine | 1,089 | 325 | 596–663 |
| 6 limbs, integrated row routine | 1,166 | 383 | 536–563 |

Each digit has 55 bits. Shifting the left operand digits by nine
before multiplication places the split at the VM's 64-bit output
boundary. MUL then returns the high digit directly. The low digit
occupies the first 55 bits of the low word. Each column accumulator has
room for all the products and one reduction term. The reduction uses the
identity `p = (3*2^49)*(2^55)^5 - 1`.

The unrolled column routine sits between the `BATCH` and row routines.
It adds 70 tagged bytes to the `BATCH` program and saves 159 ticks at
both ends of the measured range. Run `python3 demo/sqisign/field_fast.py`
to compare VM results against integer arithmetic at operand extremes,
at limb boundaries, and on seeded random inputs. The tick ranges cover
both outcomes of the final conditional reduction.


`linear_routine(1, False)` and `linear_routine(2, True)` generate
addition and subtraction over the same canonical six-limb residues.
In the standalone harness, addition took 126–156 ticks and subtraction
took 126–158. Addition starts with a carry of one to handle an exact
sum of *p* in the same reduction branch as larger sums. Subtraction
detects a negative high limb and adds *p* before packing the result.


The integrated row routine accumulates all seven columns of a product
row in registers and cancels its lowest digit immediately. The next row
rotates register assignments during assembly. The signed 128-step
challenge ladder took 2,457,045 ticks with this product and the original
six-limb linear routines, down from 2,714,883. Its tagged item grew from
865 to 935 bytes. Ordinary batched theta evaluation took 13,965 ticks
with a 733-byte tagged item, compared with 15,335 ticks and 663 bytes.

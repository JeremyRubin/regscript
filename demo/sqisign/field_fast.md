# Six-limb SQIsign field multiplication

Both programs compute the canonical residue of `a*b/R` modulo the Level I
prime for canonical operands and `R = 2^330`. The six-limb representation
uses 48 bytes. A routine receives operands in r0 and r1 and returns its
result in r0. The product preserves r14. The addition and subtraction
routines preserve r12, r13 and r14 and use no banks. The batch version emits a main-body schedule. Each standalone
measurement includes the bank directory, operand reads, and result check.

| Product implementation | Raw program bytes | Tagged 4HALF bytes | Observed ticks |
|---|---:|---:|---:|
| 11 limbs, nested REPEAT | 251 | 221 | up to 1,906 |
| 6 limbs, cursor BATCH | 441 | 255 | 755–822 |
| 6 limbs, unrolled routine | 1,089 | 325 | 596–663 |

Each digit has 55 bits. Shifting the left operand digits by nine
before multiplication places the split at the VM's 64-bit output
boundary. MUL then returns the high digit directly. The low digit
occupies the first 55 bits of the low word. Each column accumulator has
room for all the products and one reduction term. The reduction uses the
identity `p = (3*2^49)*(2^55)^5 - 1`.

Unrolling saves up to 159 ticks relative to the cursor schedule. It adds
648 raw program bytes and 70 bytes to the tagged program item. Run
`python3 demo/sqisign/field_fast.py` to assemble both variants and compare
their VM results against integer arithmetic. The sweep includes operand
extremes, limb boundaries and seeded random inputs. The tick ranges
cover both outcomes of the final conditional reduction.


`linear_routine(1, False)` and `linear_routine(2, True)` generate
addition and subtraction over the same canonical six-limb residues.
In the standalone harness, addition took 126–156 ticks and subtraction
took 126–158. Addition starts with a carry of one to handle an exact
sum of *p* in the same reduction branch as larger sums. Subtraction
detects a negative high limb and adds *p* before packing the result.

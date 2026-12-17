# SQIsign theta point evaluation

Using six field limbs in place of eleven cuts the ordinary SQIsign
point map from **59,178 to 15,335 ticks** in the `BATCH` program. It
adds 192 tagged program bytes. Both schedules check the output against
Level I known-answer test zero.

Each branch of `theta_isogeny_eval` starts with four point
coordinates and four field coefficients. The ordinary branch squares the
coordinates, applies a Hadamard transform, then multiplies each coordinate
by its coefficient. The dual-domain branch applies a second transform
before squaring.

| Input | Field limbs | Calls | Raw program B | Tagged 4HALF B | VM ticks |
|---|---:|---|---:|---:|---:|
| Ordinary | 11 | CALL | 1,674 | 759 | 59,251 |
| Ordinary | 11 | BATCH | 1,070 | 471 | 59,178 |
| Ordinary | 6 | CALL | 2,705 | 962 | 15,408 |
| Ordinary | 6 | BATCH | 2,101 | 663 | 15,335 |
| Ordinary | 6, fast | CALL | 2,821 | 1,016 | 13,066 |
| Ordinary | 6, fast | BATCH | 2,217 | 730 | 12,994 |
| Dual domain | 11 | CALL | 1,922 | 839 | 66,849 |
| Dual domain | 11 | BATCH | 1,158 | 493 | 66,756 |
| Dual domain | 6 | CALL | 2,953 | 1,038 | 17,452 |
| Dual domain | 6 | BATCH | 2,189 | 682 | 17,359 |
| Dual domain | 6, fast | CALL | 3,069 | 1,096 | 14,642 |
| Dual domain | 6, fast | BATCH | 2,305 | 749 | 14,550 |

For the ordinary BATCH schedule, six limbs save 43,843 ticks at a cost of
192 extra tagged bytes. For the dual-domain BATCH schedule they save
49,397 ticks at a cost of 189 extra tagged bytes. Each program includes
its three base-field routines. A chain reusing those routines pays their
program bytes once. Computing kernels, generating coefficients and
checking the terminal split require additional work.

The fast six-limb schedule accumulates product rows in registers. Its
addition and subtraction routines stop propagating a modular correction
when a nonzero limb absorbs the borrow. This saves 2,341 ticks on the
ordinary BATCH point and 2,809 on the dual point. Both tagged programs
grow by 67 bytes.

From the repository root, run the field layouts with the commands below.
Each replay authenticates the tagged program against its leaf, executes
the stock VM, compares all four image coordinates with the trace, and
checks rejection of a modified image.

```sh
python3 demo/sqisign/theta.py --limbs 11
python3 demo/sqisign/theta.py --limbs 6
python3 demo/sqisign/theta.py --fast
```

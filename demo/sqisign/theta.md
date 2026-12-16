# SQIsign theta point evaluation

These two examples check the branches of `theta_isogeny_eval` from
SQIsign’s Level I known-answer test zero. Each starts with four point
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
| Dual domain | 11 | CALL | 1,922 | 839 | 66,849 |
| Dual domain | 11 | BATCH | 1,158 | 493 | 66,756 |
| Dual domain | 6 | CALL | 2,953 | 1,038 | 17,452 |
| Dual domain | 6 | BATCH | 2,189 | 682 | 17,359 |

For the ordinary BATCH schedule, six limbs save 43,843 ticks at a cost of
192 extra tagged bytes. For the dual-domain BATCH schedule they save
49,397 ticks at a cost of 189 extra tagged bytes. Each program includes
its three base-field routines. A chain reusing those routines pays their
program bytes once. Computing kernels, generating coefficients and
checking the terminal split require additional work.

From the repository root, run both field layouts with the commands below.
Each replay authenticates the tagged program against its leaf, executes
the stock VM, compares all four image coordinates with the trace, and
checks rejection of a modified image.

```sh
python3 demo/sqisign/theta.py --limbs 11
python3 demo/sqisign/theta.py --limbs 6
```

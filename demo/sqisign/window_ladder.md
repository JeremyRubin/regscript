# Fixed-position affine windows for the SQIsign challenge kernel

On the signed Level I fixture, the 16-bit window program checks
`P + [c]Q` in **52,758 stock RegScript ticks** with a **7,822-byte
serialized depth-one witness**. Its 128-bit scalar and expected affine
kernel x-coordinate correspond to the first challenge ladder in the
reference verification. The wallet builds 524,288 points for that key
before funding. The leaf checks this arithmetic stage. A full SQIsign
spending policy must also bind the signature transcript and perform the
remaining isogeny verification.

| Bits per window | Windows | Points generated per key | Decoded program B | Tagged 4HALF B | Full witness B | VM ticks |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 11 | 45,056 | 3,275 | 1,742 | 8,811 | 71,408 |
| 16 | 8 | 524,288 | 3,154 | 1,619 | 7,822 | 52,758 |

The 16-bit argument stream holds the 16-byte challenge, eight
758-byte window openings and an 82-byte expected coordinate. Each opening
has a 164-byte affine point, sixteen 32-byte siblings and an 82-byte slope.
The witness also reveals the tagged program and a 33-byte control block.
[Comparison with the fixed-key comb](fixed_ladder.py)

Both layouts reserve **30,000 CU**, admitting 120,000 ticks. For a
valid opening, all loops, path lengths, operand widths and successful
checks outside the field routines have fixed costs. Inside a field call,
the variable part is the final correction. A multiplication can execute
five additional add-and-slice digit corrections, and a linear operation
can propagate a borrow through five digits. Each variable path uses
fewer than 32 instructions at up to two ticks each, including the
one-byte boolean tests. Each window makes 33 base-field calls, and the
final coordinate comparison makes ten. Adding 64 ticks per call to the
signed fixture bounds every valid challenge at 70,294 ticks for 16-bit
windows and 95,280 ticks for 12-bit windows. [Field routines](field_fast.py)

## Key commitment and affine addition

The wallet derives the public basis from its SQIsign public key and
converts it to a short Weierstrass model. The benchmark uses the checked
public basis captured from the pinned verifier. Before funding, the wallet
constructs each window's Merkle root from **every digit**. Window `j`,
counted from the least significant end, has points
`T(d) = bias + [d·2^(j·w)]Q` including digit zero. The roots, initial
point and curve conversion constants depend only on that public basis.
Each spend selects paths and slopes using its own challenge. A program
generator needs a trusted derivation of the key's basis when building
the roots. [Basis construction and order checks](comb_basis.py)

The bias alternates between `+4P` and `−4P`. With an even number of
windows, start at `P` and add `+4P` first. With an odd number, start at
`5P` and add `−4P` first. The accumulator's coefficient of `P` is thus
always one or five and ends at one. The selected point's coefficient is
four or minus four. Independence of `P,Q` in the level's order-2¹³⁰
basis prevents an accumulator from equaling the selected point or its
negative, even for a zero digit.

For each window, script extracts its digit, checks the addressed SHA-256
path to that window's committed root, and reads the proposed slope. It
rejects any slope component outside the canonical base field before
calling the arithmetic routines. For accumulator `(x,y)` and selected
point `(u,v)`, it requires `u ≠ x` and `λ(u − x) = v − y` in Fp². These
checks uniquely determine the slope. It updates
`x′ = λ² − x − u` and `y′ = λ(x − x′) − y`. The final equality converts
the expected canonical Montgomery x-coordinate to the short model.
All inversions for the proposed slopes take place off-chain. [Window program](window_ladder.py)

## Replay and precomputation

```sh
python3 demo/sqisign/window_ladder.py --bits 16 --runs 21 --export build/sqisign/ladder/window-16.reg
python3 demo/sqisign/window_ladder.py --bits 12
```

Each replay checks the signed, zero, one, high-bit and all-ones scalars.
The signed x-coordinate matches the independent upstream ladder output.
Mutation checks cover the scalar, selected point, Merkle sibling, slope and
result, including adding the field prime to a valid slope or coordinate.

The generator streams one window's points into its Merkle tree and
retains only the roots and requested openings across windows. Larger
windows reduce on-chain additions and increase per-key precomputation.
A wallet can cache the position trees for later spends or regenerate
each tree to obtain a path. The 16-bit layout has 131,071 hash nodes per
window, roughly 4 MiB of raw hashes before object overhead.

# How many signatures can the stateless research profiles expose?

The grouped Winternitz code tree model gives an observer `2^43` honest
signatures. The chance that these signatures reveal enough to answer
the bottom layer of one new random challenge is at most **`2^-128`**.
The ten-tree FORS example reaches `2^35` queries under the same test.
A safe signing lifetime also requires a bound for the rest of the
scheme and for an attacker who can search for challenges.
[SPHINCS+ specification, §9.3.3](https://sphincs.org/data/sphincs%2B-r3.1-specification.pdf#page=51)

## The quantity measured

Take `q` honest signing queries for distinct messages under one key.
Then draw one independent, uniformly random 256-bit challenge. We ask
whether the previous signatures revealed enough to supply the part of
the signature below the upper trees, called the **bottom opening**. In
the FORS example, that means having the requested secret in all ten
trees at the selected forest position. In a Winternitz code tree, an
observer can also hash a disclosed value forward along the same chain.
The guarded-graph estimate gives the observer extra information to
obtain an upper bound. Each probability averages over the signing
history and the new challenge.

Assume fresh independent hashes in the signer's challenge search.
The WCT signer takes the first digest passing five local codeword checks.
The tested bits are disjoint from the forest position and leaf indices.
Its accepted tuples are uniform among the legal ones, independently in
the five trees. The **fresh test digest is raw** and must pass those checks
itself. We can grant the history a bottom opening for each distinct query
even if signing fails, instead of selecting a history by which upper
signatures succeeded. Replaying the same deterministic signature adds no
information. Each upper Winternitz address signs one fixed child using the
same first passing counter. [Forest and upper constructions](yukon-register-signatures.md#specification) ·
[Grouped forests](fast-wct-signatures.md#forest-opening)

The comparison uses a probability of at most **2⁻¹²⁸ per fresh raw
challenge** as its benchmark. The middle columns round down to whole
bits. An entry of 129 means an upper bound at or below 2⁻¹²⁹. The last
column uses power-of-two workloads and the calculations below.

| Bottom construction | Position bits | At 2³² signing queries | At 2⁴⁰ signing queries | Largest power-of-two workload meeting the benchmark |
| --- | ---: | ---: | ---: | ---: |
| Compact WCT (both radices) and WCT5 | 42 | 150 | 129 | **2⁴⁰** |
| Grouped WCT (both profiles) | 45 | 156 | 139 | **2⁴³** |
| Ten-tree FORS | 40 | 136 | 113 | **2³⁵** |
| Twelve-row guarded graph | 40 | 144 | 118 | **2³⁸** |

The table gives **research workloads**. A full signing limit needs a
forgery analysis for the entire signature. In particular, the verifier
accepts a supplied salt and an attacker can choose among many hash
trials. For a fixed-size honest history and `T` independent fresh
test digests, the chance that any is covered is at most `T` times the
single-digest bound. A proof for adaptive signing and hash queries must
also cover the hypertree, interactions among transcripts, key derivation,
hash collisions and preimages. Quantum queries require their own analysis.
These calculations give no probability for private-key recovery.

## FORS

Let `R` count earlier openings at the fresh digest's position. Under the
model, `R` has the binomial distribution with parameters `q` and
`2^-h`, where `h` is the position width. Given `R = r`, each of the ten
trees has `r` independent draws from 8,192 leaves. The ten lists of
indices are independent at that fixed occupancy. The exact coverage
probability is therefore

```text
E[(1 − (1 − 1/8192)^R)^10].
```

The calculator uses the upper bound `E[(R/8192)^10]`. This gives a
degree-ten polynomial whose binomial expectation can be evaluated with
exact rational arithmetic. At 2³⁵ signing queries the result is below
2⁻¹³⁰. At 2⁴⁰ it gives 113 whole bits under the same criterion.
[FORS layout](yukon-register-signatures.md#fors-bottom) · [Calculator](demo/bottom_coverage.py)

## Winternitz code trees

Each of five trees has `L = 512` leaves. At a selected leaf,
`C = 100,640` legal five-digit tuples have sum 118 and digits in
`0..31`. A single opening covers only its own legal tuple by forward
chain steps. Any other tuple of the same sum needs an earlier state on
at least one lane. Two openings at that leaf can cover additional
tuples. Counting legal triples (two independent openings and a target)
gives a covered fraction `a = 40235981023 / 1199203696640`, about 3.36%.

For that count, complement each digit as `z_i = 31 − d_i`, so the five
complements sum to 37. For a fixed legal target `z` and a subset of
lanes `S`, let `n_S` count legal tuples with values strictly below
`z_i` in every lane of `S`. There are `n_S²` ordered pairs with both
openings too low in all those lanes. Inclusion–exclusion over the 32
subsets counts pairs covering every lane. Sum over targets and divide
by `C³` to obtain `a`.

Given `r` earlier openings at the forest position, an upper bound for
one tree **conditional on a legal target tuple** is

```text
b(r) = r/(L C) + binom(r,2) a/L² + binom(r,3)/L³.
```

The terms cover one, two and at least three hits on the selected leaf.
The last term grants every legal tuple when three or more signatures
hit it. Given `r`, the five trees have independent indices and tuples.
The probability bound for one raw digest is therefore
`(C/2^20)^5 E[b(R)^5]`. The first factor is the probability of five
legal codewords in an unfiltered digest. For example, at 2⁴⁰ queries in
a 42-bit profile the bound is about `2^-129.15` per raw digest, or
`2^-112.24` conditional on all five checks passing. A raw digest passes
with probability about `2^-16.91`. This uses the
occupancy approach from the earlier Yukon WCT5 work with the parameters
of these Bitcoin profiles. [Yukon WCT5 occupancy calculation](https://github.com/Layr-Labs/shrincs.golf/blob/407df772d59e7586c6afce77e397b6d68ee1a542/submission/ShrincsGolfCandidate/Wct5/Security/WctOccupancy.lean) ·
[Exact tuple and binomial counts](demo/bottom_coverage.py)

## Guarded graph

Each of twelve rows selects an owner tree and a leaf in that tree. The
opening discloses a guard chain state for the leaf and four sibling
chain states along its path. The four sibling digits lie in `0..3`. The
guard digit equals 12 minus their sum, giving 256 possible five-digit
tuples. A disclosed chain state can be advanced under the same address.

Suppose `o` earlier openings visited the target row owner and `c` of
them chose the target leaf. If `c = 0`, the guard is unavailable. If
`c = o > 0`, all visits followed the same path. Each target digit must
be at least the smallest disclosed digit on its own chain. In particular,
with one visit the fixed sum forces an exact match on all four sibling
digits, with probability 1/256. If `0 < c < o`, another path could
disclose additional sibling states. The calculation grants all four
sibling digits in this case and requires only a reachable guard. Chain
addresses include the row and owner even where two owners share a child.
[Guard and edge definitions](yukon-register-signatures.md#guarded-graph-bottom)

For the same-path case, count the fraction of legal targets covered by
`c` independent legal tuples. For each target and each subset of its
five coordinates, count tuples that exceed the target on every coordinate
in the subset. Raising that count to power `c` and applying
inclusion–exclusion counts histories that can reach each coordinate.
For the guard-only case use just the guard coordinate. With two visits
to the same leaf the same-path fraction is about 17.72%.

Adjacent rows share selector nibbles. To account for this dependence,
condition on `m` earlier openings at the fresh position. Track both
the number `b` matching the low owner nibble and the number `o`
matching the entire owner. At row zero a previous opening matches the
full owner, just the low nibble, or neither with probabilities `1/32`,
`1/32` and `30/32`. On each row, each path has probability `1/16` of
matching the fresh leaf nibble. Count matches separately among the
`o` full-owner paths, the `b−o` low-nibble-only paths and the remaining
`m−b` paths. Call these counts `c`, `d` and `z`. Weight this transition
by the applicable codeword fraction above. The next row has `c+d` full
matches and `c+d+z` low-nibble matches. The row digit bytes are
independent of the selectors, so the recurrence can apply their
coverage factors at each step.

For `R ~ Binomial(q, 2^-40)` and `λ = q/2^40`, the factorial moment
gives `Pr(R ≥ m) ≤ E[binom(R,m)] ≤ λ^m/m!`. Use that bound for each
occupancy from 1 through 39 and grant full coverage to the tail at 40
or more. At 2³⁸ signing queries the resulting upper bound is about
`2^-128.39` per fresh digest. At 2³⁹ the bound is about `2^-123.89`.
[Guarded-graph calculator](demo/graph_coverage.py)

## Reproduce the table

Run both calculators from the repository root with Python 3. The
displayed logarithms are rounded after calculating the bounds.

```sh
python3 demo/bottom_coverage.py
python3 demo/graph_coverage.py
```

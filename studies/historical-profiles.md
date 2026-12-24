# Historical RegScript profiles

Use this page to interpret older fixtures, including the
[Recursive Stwo result-tape replay](stark/routines/release.md).
The [current RegScript specification](../register-script.md#specification)
defines the proposed leaf and its execution rules.

The reference implementations replay two earlier experiments. Their
control headers are `e9` for the flat `e8` leaf and `f7` for the
result-tape `f6` leaf. Both have fifteen registers and two initially
empty stacks sharing a 1,000-value limit. They require both stacks
empty and the stream exhausted at ordinary exit. They have no memory region
directory or inline memory operands. In the ordinary bytecode for these
profiles the entire family-`b` operation range `2f–ff` is reserved for
SUCCESS. The flat leaf starts at its first instruction. Its empty
depth-zero witness is `03 00 00 01 e9` and leaves 676 work units.

## Routine programs

The authenticated `f6` program begins with a definition table. Its
schedule occupies all bytes after the table. Every integer in this
outer encoding uses shortest-form unsigned LEB128 in the uint32 range,
except the two one-byte counts in each definition. Ordinary instruction
bodies retain their own wire encoding.

1. Read the number of definitions in 1–255. For each, read an argument
   count `A`, a result count `R`, a nonzero byte length and exactly that
   many body bytes. Require `A + R ≤ 15`. Structurally scan each body,
   including unused definitions and both arms of every `IF`. Any
   `SUCCESS` marker fails the leaf. Record the
   greatest number of simultaneously enclosing `REPEAT` instructions
   in each definition. The ordinary nesting limits apply.
2. Begin with an empty ordered list of saved results. A schedule token
   `2 + i` calls zero-based definition `i`, which must exist. Read one
   argument selector per argument. Selector zero introduces a length
   in 0–520 and that many literal bytes. For selector `u > 0`, decode
   `u − 1` using zigzag (`0, 1, 2, 3, …` mean `0, −1, +1, −2, …`).
   Add the signed delta to the previous distance for this definition and
   argument position. Require the new distance in 1 through the current
   result count, with 1 naming the newest result. Save that distance.
   Literal arguments leave their distance unchanged.
3. At each call require the enclosing schedule loop depth plus the
   definition's maximum repeat depth to be at most four. Copy the
   arguments into `r0` through `r(A−1)`, execute the body, then append
   copies of `rA` through `r(A+R−1)` in order. All registers, the
   ordinary stacks, the stream cursor, curve selection and work balance
   persist across calls. Only the schedule can call routines. Bodies
   cannot call other bodies, and return addresses take no VM storage.
4. Token `0` followed by a count in 1–256 repeats the entire remaining
   nonempty schedule that many times. At most one such token may occur.
   Each visit starts with the saved results that existed at loop entry.
   Reset every distance to zero at program entry and at the beginning
   of each visit. Ordinary VM state persists between visits. The
   schedule loop exposes its zero-based ordinal to the body. An inner
   `REPEAT` exposes its own ordinal and restores the enclosing one on
   exit.
5. Token `1` is valid only inside the schedule loop. Read one direct
   backward distance per visit. Validate every distance against the
   current list, then append a copy of the value indexed by the current
   visit's distance. A malformed token, argument or selection fails
   the entire input. The ordinary final stack and stream checks apply.

For physical input witness size `W`, the sum of saved payload lengths
plus **four bytes per saved result** must never exceed
`min(4,000,000, 16 × W)`. Rewinding at the start of a visit discards
that visit's local results. A routine body's length is bounded by its
enclosing authenticated program and the physical witness limit. Each
ordinary short `REPEAT` inside it retains its one-byte body length.

For these work charges, `U(x) = ceil(x/8)`. Debit one unit per
definition and per executed schedule token. Each bound argument and
each appended result costs
`U(value bytes)`. A selection additionally costs one unit per candidate.
Each reset of all distance predictors costs `U(4 × sum of argument
counts)`. Body instructions pay their ordinary charges. These rates
and the result storage bound are draft parameters.

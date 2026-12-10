```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Scoped Authorization Delegation for P2MR
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A Pay-to-Merkle-Root (P2MR) output can commit to a delegation leaf that
requires an earlier input of the same transaction to spend through a
specified Merkle subtree. The leaf selects its sibling, an ancestor, or
its complete output root. An earlier input can authorize several later
inputs, including inputs with different output roots. A transaction
validator resolves the dependencies from the authenticated input paths.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

A transaction spending several outputs under a common signing policy
ordinarily carries a signature for each input. This is expensive for
large post-quantum signatures. A one-time key must also avoid signing
two distinct input digests. An output whose creator wants one signature
to authorize a group can offer delegation as an alternative spending
path. The source can belong to an existing policy whose script and tree
were constructed before the delegated output.

## Specification

### Applicability

This draft assumes the depth-zero spending change proposed in BIP 360
PR 2388. Each P2MR spend authenticates its selected TapLeaf and applies
its leaf-version rules at every depth. The earlier automatic-success rule
would let an unsigned depth-zero copy of a signing leaf authorize a
delegation.
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki) · [Depth-zero proposal](https://github.com/bitcoin/bips/pull/2388)

Use a distinct even P2MR leaf version, here called `V_DELEGATION`.
Its numeric assignment and activation are open. The signature
applications in this suite use an independently proposed register
leaf. A source can use any valid P2MR leaf version.

### Authenticated input paths

For each native P2MR input, perform the BIP 360 witness framing and
control-block checks. Let `v` be its leaf version, `p` the selected
leaf contents, and `m` the control-path depth in 0 through 128.
Number the 32-byte siblings `e[0] … e[m−1]` nearest the leaf first.
Compute the following using Bitcoin CompactSize (`CS`) and the BIP 341
tagged hashes. `||` denotes byte concatenation.

```text
k[0]   = TaggedHash("TapLeaf", v || CS(len(p)) || p)
k[d+1] = TaggedHash("TapBranch", min(k[d], e[d]) || max(k[d], e[d]))
```

Compare hashes in unsigned lexicographic order. Require `k[m]` to equal
the 32-byte P2MR witness program of the spent output. Only `k[0] … k[m]`
are on the selected path. Merely revealing a sibling `e[d]` does not
export that sibling. [P2MR spending rules](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki)

### Delegation leaf and witness

The first byte of `p`, when present, selects the rule below. A target is
a required 32-byte commitment. The scope `s` is the lowest selected-path
position this input can export.

| Selected leaf | Target | Scope `s` | Required path |
| --- | --- | ---: | --- |
| `V_DELEGATION`, empty `p` | Complete root `k[m]` | `m` | Any depth |
| `V_DELEGATION`, first byte `00` | Immediate sibling `e[0]` | 1 | `m ≥ 1` |
| `V_DELEGATION`, first byte `01` through `80` | Ancestor `k[b]`, where `b` is that unsigned byte | `b` | `m ≥ b` |
| `V_DELEGATION`, first byte `81` through `ff` | None | 0 | Any depth |
| Other P2MR leaf versions | None | 0 | As required by that version |

The first three rows are *active delegation*. An unmet path requirement
invalidates the spend. Bytes following the selector are permitted without
a separate length limit beyond the ordinary P2MR and block limits. They
are included in the leaf commitment and ignored by selector resolution.

An active witness MUST contain exactly two elements in serialization
order, the leaf contents and the control block. An annex or an initial
stack argument invalidates the spend. An active leaf executes no Script.

First bytes `81` through `ff` are **reserved for future soft forks**.
After ordinary P2MR framing and commitment checks, those leaves succeed
unconditionally under this proposal. They follow ordinary BIP 360 annex
and witness-item rules. Wallets MUST NOT use reserved selectors when
constructing an output in reliance on a future meaning.

### Transaction-level validation

An input of index `i` exports the following set of commitments:

```text
native P2MR input: { k[d] | s ≤ d ≤ m }
other input:       ∅
```

For each active delegation at index `i`, there MUST be an input
`j < i` whose exports include its target. The source may itself be an
active delegation. A single source can satisfy any number of matching
later requirements. All inputs MUST independently pass their applicable
validation rules and the entire transaction MUST be valid. The source
executes its own leaf, in its own input context.

### Backward authorization resolution

The following scan is equivalent to the preceding rule. It receives the
paths computed above, after successful framing, commitment, selector
and active-witness checks. Ordinary input validation can be scheduled
independently.

```python
pending = set()
for inp in reversed(inputs):
    if inp.is_p2mr:
        for d in range(inp.scope, inp.depth + 1):
            pending.discard(inp.path[d])
        if inp.is_active_delegation:
            pending.add(inp.target)
require(len(pending) == 0)
```

Before each iteration, the set contains targets requested by the
already visited suffix that still need an earlier source. Removing
exports first satisfies all outstanding requests for those commitments.
Adding the current target afterwards ensures that an input cannot
satisfy its own requirement. Equivalently, for each distinct target,
an exporter must appear before the earliest input requesting it.
An invalid source makes the transaction invalid regardless of when its
ordinary Script executes.

## Rationale

An immediate sibling selector lets a new output delegate to a literal
subtree `B`. For an output rooted at
`TapBranch(Delegate(00), B)`, an earlier input may spend through any
valid path inside `B` that exports its root. That earlier output need
not contain the delegation leaf. Selecting the sibling delegation path
exports from the parent that fixes the identity of `B`.

An ancestor selector gives a portable policy. For example, a subtree
`A = TapBranch(Sign, Delegate(01))` can be placed beneath different
output roots. A spend through `Sign` exports `A`; a later input in
another output can select `Delegate(01)` and request that same `A`.
Adding a parent above `A` preserves the target. An empty selector
instead follows the full output root wherever the leaf is embedded.
A later matching source, or a source in a different transaction, cannot
satisfy these policies. Groups within one transaction may interleave.

The implicit index rule allows all earlier inputs to be considered
without writing another index into the witness. An explicit index would
need a choice when several earlier sources qualify. A rule comparing
only adjacent scriptPubKeys would constrain ordering and would exclude
shared subtrees under different roots. Validators can perform the scan
independently of Script execution order.

### Witness size and validation work

Let `n` be the leaf-content length and `m` the path depth. An active
input's serialized witness occupies
`1 + len(CS(n)) + n + len(CS(1 + 32m)) + 1 + 32m` bytes. At depth one,
an empty selector needs 36 bytes and a one-byte selector needs 37.
The source's signature witness is additional. Each input supplies its
physical witness weight and any budget applicable to its own leaf.

For `N` transaction inputs, `D` active delegates and `M` total P2MR
path levels, the scan visits at most `N + M` selected-path positions,
performs at most `D` insertions and stores at most `D` distinct pending
targets. Using an ordered set bounds comparison work by
`O((N + M + D) log(D + 2))`. Each input authenticates at most 129
path commitments. Validators can reuse those hashes and skip delegation
resolution for transactions containing no active delegates. Any cached
delegation result must cover the relevant transaction witnesses and
spent outputs. [Validation cost analysis](validation-dos-audit.md)

## Security Considerations

**Scope confinement.** Under the binding of TapLeaf and TapBranch, a
delegation target lies within every subtree the input exports. A sibling
selector exports from its parent, an ancestor selector from that
ancestor, and a root selector from its root. Two copies of the same
delegation leaf with different siblings therefore cannot transfer
authority for the bare delegation leaf between those policies. Following
an authorization chain moves to strictly earlier inputs and terminates
at a valid nondelegation path contained in the requested subtree.

**Permissive paths.** An earlier input spending `TapBranch(B, TRUE)`
through the `TRUE` sibling exports its own selected leaf and their
parent. It does not export `B` merely because the control block reveals
`B`. If `B` itself contains a permissive path, a valid spend through
that path can export `B`. This applies to ordinary `OP_TRUE`, successful
`OP_SUCCESSx` and unknown leaf versions under their current rules.
Future rules whose authorization depends on enclosing Merkle context
must narrow exports to an appropriate scope or remove them. Broadening
exports could make previously invalid transactions valid.

**Depth zero and embedding.** A depth-zero source exports only its leaf
hash and must satisfy that leaf's spending rule. A depth-zero active
byte selector fails its path requirement. A depth-zero active empty
selector requires its own leaf hash. Under Merkle binding only the same
active leaf could originate that hash, and at nonzero depth it exports
only from its root. A chain of such depth-zero inputs therefore has no
origin. A tree made entirely of `Delegate(01)` children likewise has no
origin for its parent.

A leaf at depth 128 inside `B` can authorize a sibling delegation in
another output even though embedding `B` there puts that leaf at depth
129. The source proves its own depth-128 path and the delegate proves
its own immediate sibling. Repeating this construction requires distinct
spent inputs and a valid originating path. Every revealed control path
still has depth at most 128.

**Transaction coverage.** The delegate proves that the source's
spending conditions succeeded in the source's context. If an older
source satisfies a relative timelock, delegation through it need not
establish the same age for another UTXO. Wallets must decide which
conditions each input must independently enforce. `SIGHASH_DEFAULT`
binds all input outpoints, amounts, spent scriptPubKeys, sequences and
all outputs. `ANYONECANPAY` can leave other inputs unbound, and
`NONE` or `SINGLE` can leave outputs unbound. Consensus does not infer
the intended authorization policy from a signature. [BIP 341](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki)

**Wallets and light clients.** A single one-time signature can cover a
group of inputs when its digest commits to the intended transaction.
Key retirement still applies to replacements, conflicting transactions
and off-chain signatures. Revealing the paths can link outputs with
distinct roots. Alternative valid leaves, control paths and other
inputs' witnesses can change the wtxid. A light client independently
checking authorization needs authenticated spent outputs, earlier input
witnesses and the applicable source validations. Transaction inclusion
alone cannot establish them. [One-time signing state](one-time-wots.md#key-retirement)

## Backward Compatibility

The new leaf restricts spending under an unassigned P2MR leaf version.
Activation depends on P2MR, the stated depth-zero rule and allocation
of the leaf version. Until activation wallets must not rely on this
proposal to secure funds. The proposal leaves transaction serialization,
non-P2MR inputs' spending rules and transaction weight as defined by
their respective BIPs. Source matching takes place entirely within the
spending transaction.

## Verification

The reference test suite checks the signed two-input transaction,
its signature and witness mutations, and the scope-resolution vectors.
The RegScript verifier proof concerns an individual register leaf.
The transaction-wide delegation scan, including source order and
scope propagation, remains open for formal verification.
[Signed vector and scope tests](demo/test_delegation.py) ·
[Register leaf proof boundary](register-script.md#verification)

## Test Vectors

This vector uses `ea` as a **test-only** delegation leaf version.
It assumes the two spent outputs below exist, ordinary finality and
fee rules permit the spend, and the specified P2MR and delegation rules
are active. Input zero spends a depth-zero tapscript consisting of
`PUSH32 <x-only key> CHECKSIG`, with a 64-byte BIP 340 signature and
`SIGHASH_DEFAULT`. Input one selects a sibling delegation with payload
`00`. Hex strings are in serialization order.

| Field | Hex |
| --- | --- |
| Source leaf hash `B` | `a5f4dd9bd9e8664ec5d1b97819e523b297ea9c7f8daa0b2e96e6460060333e5f` |
| Delegation leaf hash | `b58431e333cf42a25b6553a03d24810f55ea57e60851252b622c259d664e0d7a` |
| Delegate output root | `60ef6909899ae6aa3aee8924889b7032203ba48eae7d8082b154065eb4bb3828` |
| Source TapSighash digest | `26d98c30aa4ccd67f3cf948cd122a341da9942a96fd19c66782b5dfa25b89e76` |
| Spent output zero (`CTxOut`) | `a086010000000000225220a5f4dd9bd9e8664ec5d1b97819e523b297ea9c7f8daa0b2e96e6460060333e5f` |
| Spent output one (`CTxOut`) | `400d03000000000022522060ef6909899ae6aa3aee8924889b7032203ba48eae7d8082b154065eb4bb3828` |

The complete witness transaction is the concatenation of the following
lines. Its expected result is **valid**.

```text
02000000000102
11111111111111111111111111111111111111111111111111111111111111110000000000fdffffff
22222222222222222222222222222222222222222222222222222222222222220000000000fdffffff
01f88f040000000000225220a5f4dd9bd9e8664ec5d1b97819e523b297ea9c7f8daa0b2e96e6460060333e5f
0340758a1126ec0ef21dbe9bb9179b28b6135ce2aed34be5d8f7501ef74a2b203a026089c1735c60b234c455cec47c2f79b17f06c12afe222483eb4b3448217dc72a
2220f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9ac01c1
02010021eba5f4dd9bd9e8664ec5d1b97819e523b297ea9c7f8daa0b2e96e6460060333e5f
00000000
```

The pending set becomes `{B}` at input one and empty at input zero. Each
of the following mutations to the original vector has result **invalid**.

| Single change | Failing condition |
| --- | --- |
| Replace the first byte of the source signature (`75`) with `74` | Invalid source signature |
| Replace the delegate witness with `03 00 01 00 21` followed by its original control block | Extra empty witness argument |
| Replace the delegate witness count with `03` and append the one-byte annex item `01 50` to that witness | Annex on active delegation |
| Replace the last byte of the delegate control block (`5f`) with `5e` | Invalid Merkle commitment |

### Scope-resolution vectors

The following cases test the scan independently of signatures. The
notation `X(Y,Z)` means an input selecting leaf `X` with authenticated
siblings `Y`, then `Z`. Use the hashes from the signed vector: `B`
is the signing leaf, `D` the sibling delegation leaf, and
`R = TapBranch(D,B)` its output root. Let `T` be the version-`c0`
leaf containing `51`, `A` the version-`ea` leaf containing `01`,
and `E` the version-`ea` empty leaf. Each test assumes the individual
commitments, framing and ordinary source scripts have passed.

| Inputs in transaction order | Result | Reason |
| --- | --- | --- |
| `B(), D(B), D(R)` | Accept | The first delegate requests `B` and exports `R` for the second delegate |
| `D(B), B()` | Reject | Source appears after the request |
| `T(B), D(B)` | Reject | The first input selects the sibling beside `B` and exports only `T` and their parent |
| `B(), D(B), D(D)` | Reject | The first delegate exports `R`; the final input requests its unexported leaf `D` |
| `B(A), A(B,T)` | Accept | The fixed parent of `A` is `TapBranch(B,A)` under either outer embedding |
| `B(E), E(B,T)` | Reject | The empty selector follows the new complete root above `TapBranch(B,E)` |
| `E()` | Reject | The depth-zero root request has no earlier origin |

## Reference Implementation

The Python model authenticates each P2MR path, classifies its leaf and
checks the transaction-wide requirements. Ordinary source Script and
transaction validation are the host's responsibility. The regression
test decodes the signed transaction directly from this draft, checks
its source against the BIP 340 verifier, and exercises the scope and
witness cases above. Run from the repository root with
`python3 -m unittest discover -s demo -p test_delegation.py`.
A full-node integration and worst-case measurements of the validation
pass remain open. [Reference model](demo/delegation.py) ·
[Signed vector and scope tests](demo/test_delegation.py)

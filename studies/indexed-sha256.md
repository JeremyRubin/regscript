```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Indexed SHA256 Chains and Binary Merkle Paths
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

> **Historical design study.** The candidate suite uses [Register Script](../register-script.md).

## Abstract

This proposal defines two opcodes for a P2MR Compressed Tapleaf.
`OP_SHA256V_CHAINS` advances independent hash chains from individually
specified starting steps. `OP_SHA256V_PATH` computes a node from a leaf
and an ordered binary authentication path. Each SHA256 call incorporates
an application-supplied prefix and two fixed-width address fields.
Script selects the address width and digest length.

## Copyright

This BIP is licensed under the BSD-3-Clause license.

## Motivation

A verifier for a hash-based signature can express every addressed hash
in ordinary Script using a vector SHA256 operation. Unrolling all its
possible chain steps still consumes decoded opcode positions even when
only a fraction execute. A Merkle path also repeats the same child
ordering and parent-address computation at every level. These opcodes
express both operations with bounded inputs and charge for the hashes
they actually perform. The application supplies the tree geometry,
chain endpoints, domain prefix and expected root. [Compressed Tapleaf study](compact-fips205.md)

## Specification

### Scope and common rules

The opcodes apply to an activated P2MR `V_COMPRESSED` leaf at Merkle
depth greater than zero. Deployment must assign two distinct
`OP_SUCCESSx` bytes and remove them from unconditional-success
processing in this leaf version. Each occurrence occupies one decoded
opcode position in the expanded Script. A skipped instruction has no
stack effect and incurs no work debit. [Compressed Tapleaf](compressed-tapleaf.md)

Stack diagrams read from bottom to top. Every numeric operand,
including each chain start, must be a minimally encoded nonnegative
ScriptNum of at most four bytes. Thus its maximum value is
`2^31 - 1`. Let `BE(x,w)` encode unsigned integer `x` in exactly
`w` big-endian bytes, filling leading bytes with zero. Let `H_s(m)`
be the first `s` bytes of the ordinary SHA256 digest of `m`.

Each instruction takes `k` existing prefix items in stack order.
Let `P = p[0] || ... || p[k-1]` and `a = len(P)`. A prefix item may
be empty and must be at most 520 bytes. For `k = 0`, `P` is empty.
The hash input contains the raw bytes in the specified order. Length
fields, framing and implicit domain tags are absent. Require
`1 <= width <= 8` and `1 <= size <= 32`. These ranges describe the
bytes written into a hash or taken from its digest. Numerical inputs
remain subject to the four-byte ScriptNum rule.

An executed instruction fails if any specified stack item is missing,
a bound or encoding check fails, or the available work counter is
insufficient. Validate all operands and reserve the full debit before
hashing. On success, replace exactly the indicated part of the main
stack with the result. Earlier main-stack items and the altstack retain
their values and order.

### OP_SHA256V_CHAINS

```text
... state[0] ... state[n-1] start[0] ... start[n-1] p[0] ... p[k-1] n end width size k
→ ... result[0] ... result[n-1]
```

Require `1 <= n <= 64`, `0 <= k <= 61`,
`a + 2*width + size <= 1024` and `end <= 2^(8*width)`.
For every lane `i`, require `len(state[i]) = size`,
`start[i] <= end` and `end - start[i] <= 256`. Apply these checks
also to lanes that perform no hashes.

```text
for i = 0, ..., n-1:
    v = state[i]
    for j = start[i], ..., end-1:
        v = H_size(P || BE(i,width) || BE(j,width) || v)
    result[i] = v
```

The common upper endpoint is exclusive. For example, `width = 1` and
`end = 256` permit a final encoded step of `0xff`. A lane starting
at `end` returns its input state unchanged. All `n` endpoints are
returned in input order.

### OP_SHA256V_PATH

```text
... sibling[d-1] ... sibling[0] node p[0] ... p[k-1] index d width size hash_leaf k
→ ... result
```

Require `0 <= d <= 128`, `0 <= k <= 60`,
`a + 2*width + 2*size <= 1024`, `index < 2^(8*width)` and
`hash_leaf` equal to zero or one. The node and each sibling must be
exactly `size` bytes. The parent preimage bound applies even when
`d = 0`. The sibling nearest the leaf is `sibling[0]`, immediately
below the node on the main stack.

```text
v = node
q = index
if hash_leaf == 1:
    v = H_size(P || BE(0,width) || BE(q,width) || v)
for h = 1, ..., d:
    if q is even: children = v || sibling[h-1]
    else:         children = sibling[h-1] || v
    q = floor(q/2)
    v = H_size(P || BE(h,width) || BE(q,width) || children)
result = v
```

The index is an absolute node address. Bits above the low `d` bits
may identify a subtree in a larger forest, so the final `q` may be
nonzero. For `d = 0` the result is the input node or its addressed
leaf hash according to `hash_leaf`.

### Resource accounting

Both operations draw from the compressed leaf's per-input counter,
initially `50 + w` for physical witness size `w`. For an `m`-byte
message in `t` logical segments, write
`C(m,t) = ceil((m+9)/64) + ceil(t/8)`. It charges every SHA256
compression block including padding and every group of up to eight
segments. With `u = a + 2*width + size`, the illustrative debits are

```text
CHAINS: 1 + ceil((k+2*n)/8)
          + sum_i(end-start[i]) * C(u,k+3)

PATH:   1 + ceil((k+1+d)/8)
          + hash_leaf * C(u,k+3) + d * C(u+size,k+4)
```

The setup debit applies even when the operation performs zero hashes.
Use checked arithmetic. Prefix midstate reuse and parallel hashing
yield the same results and incur the same semantic debit. The final
tariff requires block-level benchmarks. [Shared resource accounting](resource-accounting.md)

## Rationale

The Compressed Tapleaf benchmark for SHA2-128s WOTS+ sets `n=35`,
`end=15`, `width=4` and
`size=16`. The lane and step fields supply the chain and hash-address
components. The same program uses one path instruction per FORS tree
with `hash_leaf=1` and one per XMSS layer with `hash_leaf=0`.
FORS needs the nonzero high bits of the absolute node index at some
subtree roots. Script supplies the address type, key material and all
verification conditions. [Measured alternatives](compact-fips205.md)

## Security Considerations

The application must authenticate fields whose values affect
authorization, provide unambiguous boundaries and domain separation
where required, and check the final result. A short digest reduces
the space of possible outputs. The per-hash bounds limit a preimage
to 64 segments and 1,024 bytes. The worst single chain instruction
can request 16,384 hash invocations, which makes precharging the
entire request necessary.

## Backward Compatibility

Wallets relying on these semantics must wait for P2MR, the compressed
leaf, the shared counter and the required opcodes to activate.
This draft leaves opcode bytes and activation parameters unassigned.
The candidate rules apply only in the specified leaf version.

## Reference Implementation and Test Vectors

The [indexed hash functions](../demo/indexed_hash.py) implement the byte
equations and debits. The [Script interpreter](../demo/script_vm.py) checks
stack operands using provisional opcode bytes. The
[opcode tests](../demo/test_indexed_vm.py) cover independent lane starts,
absolute parent indices, sibling order and rejection on invalid inputs
or insufficient budget. The [full signed spend](../demo/vectors/studies/compact_fips205_hints_spend.json)
executes both opcodes.

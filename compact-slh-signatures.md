```
  BIP: ?
  Layer: Applications
  Title: Compact SLH-DSA Subtree Directory for P2MR
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A wallet can shorten a Pure SLH-DSA-SHA2-128s signature from 7,856 to
**7,440 bytes** without tracking which signatures it has already made.
Before funding the output, it commits to a directory of the key’s 512
upper subtrees. Each spend uses one 288-byte Merkle proof from that
directory in place of the 704-byte XMSS signature. The signer still
makes one ordinary FIPS signature per spend. With the archived public
certificate, anyone can expand an accepted compact signature to a
standard one on the same transaction digest.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

Each of the 512 WOTS+ keys in the top layer signs one fixed child root.
For a given key, every standard signature uses the same WOTS+ signature
and nine sibling hashes there. The wallet can commit to the child roots
once, before funding. When it spends, the node checks only the directory
proof for the child root the signature uses.
[FIPS 205, sections 6–7](https://doi.org/10.6028/NIST.FIPS.205)

## Specification

### Enrollment and key descriptor

Use a standard 32-byte SHA2-128s public key `PK = PK.seed || PK.root`.
For each top-layer leaf index `j = 0..511`, obtain the following public
record:

* `X[j]` is the 16-byte root of the XMSS tree at layer 5 with tree
  address `j`.
* `A[j]` is the 704-byte standard XMSS signature over `X[j]` at layer
  6, tree 0, leaf `j`. It consists of 35 WOTS+ elements and nine XMSS
  authentication siblings, each 16 bytes.

Derive the records from the FIPS secret seed, or collect them from
hedged standard signatures. The reference enrollment signs the
single-byte message `0x00` in the distinct ASCII Pure context
`Bitcoin/P2MR/SLH-directory/v1`, with fresh FIPS additional
randomness on each attempt. Recover `X[j]` by verifying through
layer 5 and copy the last 704 signature bytes for `A[j]`. A bounded
enrollment stops after 65,536 attempts and fails if any index is
missing. A signer with access to the FIPS randomizer computation can
screen candidate additional randomness before constructing signatures.

A wallet accepting an imported directory MUST verify all 512 records.
For each record, reconstruct the layer-6 XMSS public root from `X[j]`,
`A[j]`, `PK.seed` and address `(layer=6, tree=0, keypair=j)` using
the standard verifier. It MUST equal `PK.root`. A missing, malformed
or invalid record aborts enrollment. Serialize the public archive in
ascending index order as `X[j] || A[j]`, for 368,640 bytes in total.

Let `BE4(x)` encode an unsigned integer in four big-endian bytes.
Construct the following ordered binary tree with full 32-byte SHA256
outputs. The prefixes are single octets.

```text
L[0,j] = SHA256(0x00 || BE4(j) || X[j])
L[h,k] = SHA256(0x01 || BE4(h) || BE4(k) || L[h-1,2k] || L[h-1,2k+1])
D = L[9,0]
```

The compact public descriptor is `PK || D` (64 bytes). Its leaf
commits to both fields. Senders must authenticate this descriptor or
derive it from the checked archive before funding. Nodes need no
archive to validate the spend. An archive holder needs the selected
`A[j]` to reproduce the standard signature. A holder of the full
archive can compress and expand subsequent signatures for any index.
The 512 child roots alone occupy 8,192 bytes and suffice to construct
every directory proof. The certificate bytes serve enrollment and
standard-signature reconstruction.

### Signing, signature encoding and verification

Use the transaction digest, Pure signing context, metadata fields
and depth limits of the 197-byte base template. The register Script
draft specifies the leaf version, execution and work accounting.
[Base template](slh-dsa-sha2-128s-script.md) · [Register Script](register-script.md)

The signed digest commits to the compact program below. Choose the optional
annex before signing. Generate one ordinary SHA2-128s signature under
`PK`. Its position and top-layer certificate follow from standard
verification. Retain the first 7,152 bytes: the randomizer, all FORS
openings and the six complete lower hypertree layers. Replace the
remaining 704 bytes by the nine 32-byte siblings of directory leaf
`j`, nearest the leaf first. The siblings are in directory order,
independent of the omitted XMSS authentication path. For byte-exact
round trips a compressor MUST check the computed child root against
`X[j]` and the discarded bytes against `A[j]`. Genuine signatures and
records derived from the same signing key pass both comparisons.

The on-chain verifier reads the ordinary signature prefix and computes
`x` (the XMSS root after layer 5) and `j` from that prefix and the
signed digest. Equivalently, `j` comprises the high nine bits of the
54-bit initial hypertree tree address. Compute `SHA256(0x00 || BE4(j)
|| x)`. For heights 1 through 9, put the computed node first if the
current index is even, put the sibling first if odd, shift the index
right one bit and apply the directory parent hash at that height and
shifted index. The resulting root MUST equal the committed `D`.
Require exact consumption of the witness stream. Both ordered hash groups consume their bank entries. Place `seedpad || header || compact_signature` in one
7,568-byte witness item, followed by the
program, control block and optional annex.

### Exact program

Let `B` be the earlier 199-byte flat instruction body for `PK` produced by
`stack_program(PK, indexed_digits=False)`. Its byte offsets are fixed for
this directory template. [Body constructor](demo/register_fips205.py)

The 243-byte program uses leaf version `0xda`. Using zero-based half-open byte ranges, serialize `01 10 23 00 || B[0:49] || B[54:117] || 50 05 4d ||
B[120:197] || 1d 20 03 10 0a 0d 7d 11 0a 09 7f 0d cd ff 20 || D`.
This removes the unused public-root slice, runs six lower hypertree
layers, hashes the directory leaf with its computed index and child
root, and folds a nine-level SHA256 directory path with the existing
serial `PATH`. The four-byte directory declares 35 fixed 16-byte values in bank 0. The following 239-byte body uses the historical vector’s key and directory root.

```text
024003401120020203c1ff20ced759e99597edadb1f9f5046b08f77fd2bc6e76
81a4a2b0df3cecff3c6ed5dc34820010100610d700112003060307181e040604
01243908aa36083a08e709046b05021009130a500d103c48000c024c300c0c04
7f0b0c8c6fff1d1007021009140a288d50054d6b06023009100a239c0d000420
a00c0f0290000404036c020c0050220f30cc0001010610ef06000f6f020b301d
1007023009110a28a26b0502300912247d0b0a096f0d3a093709043909003708
1d2003100a0d7d110a097f0dcdff2075e4b85d7277b43358f25f48e8ee39262e
8a6d86f7b294c8c55c309b3a4d20bf
```

## Security Considerations

For an honestly enrolled key, fix its fully checked directory. A spend
determines a standard message digest and top index `j`. If its computed
child root equals `X[j]`, append the archived `A[j]` to its 7,152-byte
prefix. Standard verification reproduces the same six lower layers,
then verifies the stored XMSS signature at that index and reconstructs
`PK.root`. If an accepting spend yields a different child root, compare
its directory hash path to the honest one at `j`. Distinct leaf
preimages or the first distinct parent preimages with equal output
exhibit a SHA256 collision.

Use the EUF-CMA game for ordinary hedged Pure FIPS signing with
adversarially chosen messages and contexts. The reduction also applies
to a quantum adversary with classical signing queries, conditional on
the standard scheme's unforgeability and directory collision
resistance in that model. An attacker may know the entire archive. To
simulate the descriptor, the reduction issues at most 65,536 hedged **standard**
signing queries in the setup context and exposes only their directory
records. It answers each of `q` compact signing queries with **one**
ordinary signing query in the spending context and a public directory
opening. The contexts distinguish setup and spending messages even if
their application bytes coincide. A fresh compact-message forgery
therefore gives a fresh standard-message forgery, or a directory
collision. The original P2MR, key-commitment and transaction-hash
assumptions also apply to Bitcoin authorization.
[Base authorization reduction](fips205-reduction.md)

The reduction counts `q + 65,536` standard signing queries and the
extra setup/verification time. For a setup that always completes by
direct seed derivation, a bounded oracle simulator also pays its
directory-enrollment abort probability. Under independent uniform
nine-bit indices, missing any index after `m` samples has probability
at most `512 × (511/512)^m`. At the stated cap this is below
`2^-175`; the estimate depends on the index distribution. FIPS 205's
category-1 comparison covers up to `2^64` messages per key. Reserve
the enrollment-query allowance when invoking that bound. The reduction
preserves all SHA2-128s dimensions and establishes conditional
unforgeability; it confers no separate NIST approval on the compact
format and makes no strong-unforgeability claim.
[FIPS 205, sections 10–11](https://doi.org/10.6028/NIST.FIPS.205)

## Rationale

The standard and directory templates now both fund every valid
signature without an annex. The directory saves 416 signature bytes
and adds 46 program bytes. Both streams have a three-byte length
prefix, giving a net saving of **370 witness bytes per depth-one spend**.
The earlier tariff rounded
per selector and charged separately for handling each round. Funding
every valid signature then took 11,620 and 10,102 witness bytes
respectively, a difference of 1,518 bytes. The current saving comes
entirely from the wire encoding. Both templates keep the FIPS chain
lengths and widths.
[Scalar verifier and funding bound](slh-dsa-sha2-128s-script.md#test-vector-and-reference-implementation)

All 512 indices are enrolled so one ordinary signing call suffices
for every spend. A flat directory replacing **two** complete XMSS
layers would retain 6,448 signature bytes and append eighteen
32-byte siblings, giving a projected 7,024-byte compact signature.
The extra 416-byte saving requires 262,144 indexed child roots.
The roots alone occupy 4 MiB. Using the same explicit records as
this draft, one 720-byte lower record for each index and one shared
704-byte upper certificate for each of 512 groups would occupy
189,104,128 bytes. This size assumes no further archive compression.
Even one signing call per distinct index would exceed this draft's
65,536-call enrollment limit.

A smaller directory could enroll a fixed, aligned range of `2^k`
top indices. Its verifier would bind the range and index, and its
opening would contain `k` siblings. Under independent uniform indices,
a signer using ordinary hedged signing would need `512 / 2^k` calls
per spend on average to land in the range. For example, 64 entries
would use a 45 KiB archive, a 7,344-byte compact signature and eight
calls per spend on average. These are design estimates. Such a profile
would need a signing retry limit and a reduction accounting for all
signing queries and the probability of exhausting that limit.

For applications willing to bound lifetime signatures more tightly,
the April 2026 initial public draft of NIST SP 800-230 proposes
SHA2-128-24 at 3,856 bytes and up to `2^24` signatures per signing
key. It uses different parameters. Its `T_68` hashes a 1,174-byte
preimage including the padded seed and compressed address, beyond the
current register `HASH` limit of 1,024 bytes. The present directory
profile needs no change to that limit.
[NIST SP 800-230 initial public draft](https://csrc.nist.gov/pubs/sp/800/230/ipd)

## Backward Compatibility

A standard Pure signer can generate the full signature before
compression. A standalone standard verifier requires expansion with
the selected public certificate. On-chain validation requires P2MR
and the proposed register leaf. The experimental leaf byte and work
tariff are provisional.

## Verification

At revision `e93dc658`, Lean replays the historical 239-byte flat program and
checks the signed spend's receipt against the C-source model. The current
application tests check all 512 certificates in that published directory,
expand the example signature to standard format, and exercise corrupted
openings and paths. A formal theorem relating arbitrary accepted compact
witnesses to standard SLH-DSA verification remains open.
[Current interpreter proof scope](lean/README.md) ·
[Directory and expansion tests](demo/test_compact_slh_signatures.py)

## Test Vectors and Reference Implementation

| Depth-one spend | Standard scalar template | Directory template |
| --- | ---: | ---: |
| Signature on wire | 7,856 B | 7,440 B |
| Program | 197 B | 243 B |
| Witness funding all round counts, without annex | 8,220 B | 7,850 B |

For the directory template, let `R` count WOTS+ rounds in the six lower
layers. Each chain has two prefix segments and hashes a 102-byte message.
The verifier spends `3,505 + 2R + G` ticks, including 31 entry ticks.
Here `G` sums `ceil(2 × max(r − 1, 0) / 8)` across the individual
chain lengths `r`. At most 3,060 rounds and 210 chains of at most
15 rounds give `G ≤ 840` and a bound of **10,465 ticks**.
The raw program is the smaller presentation. Its 7,850-byte witness
contributes 8,014 CU, or 32,056 ticks.

The signed vector opens subtree 118 without an annex. Its six lower layers
execute 1,545 rounds on 200 nonempty chains, with `G = 414`, for **7,009 ticks**. Its public 704-byte certificate expands the compact signature to the standard 7,856 bytes. Run `python3 demo/deque_signatures.py compact-slh` to check the expansion and the funded spend. Generation screens fresh additional randomness before collecting one standard signature for each of the 512 directory indices.
[Signed spend and selected certificate](demo/vectors/deque/compact-slh.json) ·
[Historical full public archive](demo/vectors/compact_slh_catalog.bin) ·
[Directory verification](demo/compact_slh_signatures.py)

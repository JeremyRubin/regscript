```
  BIP: ?
  Layer: Applications
  Title: Compact One-Time Winternitz P2MR Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

This document specifies a 93-byte P2MR Register Script for a one-time
Winternitz signature. A signer searches for a randomizer that encodes the
transaction digest as 26 radix-32 digits summing to 543. A signature
contains the 16-byte randomizer and 26 chain states, totaling 432 bytes.
Every valid signature takes 263 chain steps to verify. The complete
depth-one input witness occupies 580 bytes. [Register Script](register-script.md)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

An output with a fresh one-time key can authorize a payment without a
signature-tree authentication path. A signer can do extra work off-chain
to shorten its signature and fit the verifier's work in the input's
natural witness budget. A separate stateless recovery leaf can authorize
a replacement transaction after the one-time key has been retired.
[Two-branch policy](p2mr-hybrid-signatures.md)

## Specification

### Key generation

Let `H` be SHA-256, `H16(x)` the first 16 bytes of `H(x)`, and `||`
byte concatenation. The profile identifier `p` is the single byte `0d`
(hexadecimal). Domain bytes `00`, `01` and `02`, lane number `i` and
step number `j` each occupy one byte.

Independently sample a uniform 16-byte public seed `P` and 26 uniform
16-byte secret chain starts `X[i]`. For each lane `i = 0 … 25`, compute
the following values. The public commitment `Q` is 32 bytes.

```text
V[i,0]   = X[i]
V[i,j+1] = H16(00 || p || P || i || j || V[i,j])    for j = 0 … 30
E[i]     = V[i,31]
Q        = H(01 || p || P || E[0] || … || E[25])
```

### Signing and verification

Fix the program, transaction, spent outputs and optional annex. Let
`M` be the 32-byte `SIGHASH_DEFAULT` TapSighash for the current input
and committed program with signature site `0xffffffff`. Reserve the
key as specified under Key retirement. After fixing `M`, the signer
MUST privately sample fresh uniform 16-byte candidates for `R` until
the following test passes.

```text
D = H(02 || p || P || R || M)
d[i] = unsigned value of bits [5*i, 5*i + 5) of D    for i = 0 … 25
sum(d[0], …, d[25]) = 543
```

Number bits from the most significant bit of the first digest byte.
The 26 digits consume the first 130 digest bits. Release the signature
`R || V[0,d[0]] || … || V[25,d[25]]` for the accepted randomizer.
No chain state is released for a rejected trial.

Given `P`, `Q`, `M` and a signature of exactly 432 bytes, parse its
first 16 bytes as `R` and its remaining bytes as 26 consecutive 16-byte
states in lane order. Recompute the digits and require their sum to
equal 543. For lane `i`, advance the supplied state from step `d[i]`
through step 30 using the key-generation recurrence. A digit of 31
requires zero steps. Hash the resulting endpoints with the public seed
as in key generation and require the resulting commitment to equal `Q`.

### Script

Place the program at depth 0 through 128 in the P2MR tree. For the
provisional register leaf version `e8`, its TapLeaf hash is
`TaggedHash("TapLeaf", 0xe8 || 0x5d || program)`. Replace byte
offsets **61 through 92 inclusive** in the listing with the raw
32-byte `Q` for the output. Offsets start at zero. All other bytes
are fixed.

```text
00 10                    # READ r0, 16-byte public seed
01 10                    # READ r1, 16-byte randomizer
d2 00                    # SIGHASH r2, DEFAULT
13 11 05 12 1d 00 01 02  # HASH r3, first 17 bytes of H(02 || p || P || R || M)
93 03 00 05 1a           # DIGITS r3, 26 consecutive five-bit digits
a4 03 00 02              # SUM_ABS r4, sum of digits as two big-endian bytes
c4 ff 02 02 1f           # VERIFY_EQUAL r4, 543
65 03 10 1d 00           # JOIN r5, 00 || p || P
50 19 0f                 # REPEAT 25, 15-byte body
36 c3 00 01 01           #   SLICE r6, d[i]
07 10                    #   READ r7, 16-byte state
ef 07 06 1f 0f 02 05 30  #   CHAIN to step 31 with prefix r5 || i, push endpoint
17 20 04 11 1d 00 99     # HASH r7, H(01 || p || P || 26 endpoints)
c7 ff 20                 # VERIFY_EQUAL r7, following 32-byte Q
3b 54 37 cf f0 26 8b d4 7e b6 96 ca 22 e4 c9 63
ee e4 8d 6f db 78 a0 c5 d8 dd ed f3 f4 c1 22 c8
```

### Witness and work

Place `P || signature` in one 448-byte witness item, followed by the program,
control block and optional annex as specified by Register Script.
[Register witness and execution](register-script.md#entry-and-exit)

| Depth-one witness field | Serialized bytes |
| --- | ---: |
| Witness element count | 1 |
| Stream item, including its three-byte length | 451 |
| Program, including its length prefix | 94 |
| Control block, including its length prefix | 34 |
| Total without annex | **580** |

The fixed charge is 329 work units under the proposed register tariff.
Each 36-byte chain-step preimage occupies one padded SHA-256 block.
Every accepting spend executes `26 × 31 − 543 = 263` steps and consumes
592 units. The depth-one witness funds `656 + 4 × 580 = 2,976` units.
[Work accounting](register-script.md#work-accounting)

### Key retirement

Allocate each one-time key to exactly one output. Before signing, the
signer MUST durably mark the key unavailable for all subsequent signing
operations, including on other devices or restores from backup. This
reservation must be atomic across retries and concurrent requests. A crash
after reservation burns the key. A wallet may retransmit an identical
signed spend from a saved copy. It MUST NOT generate another signature
with that key to replace a transaction, adjust an annex, change a fee,
or respond to a reorganization. A receiving address must not be reused
for a second deposit.

Off-chain disclosure and conflicting transactions can expose multiple
states from the same chain before a transaction reaches a block. Key
retirement therefore applies at signing time. A separately authorized
recovery branch can spend a still-unspent output after key retirement.
[RFC 8391, §3.1](https://www.rfc-editor.org/rfc/rfc8391#section-3.1) ·
[Two-branch signing state](p2mr-hybrid-signatures.md#one-time-signing-state)

## Rationale

Two distinct accepted digit strings have the same sum. At least one
component must decrease to get from the first string to the second.
This gives the verifier a fixed number of steps and lets the signature
omit separate checksum chains. The specified sum of 543 leaves 559 work
units available. Even the maximum of 806 rounds would fit the
depth-one witness. Raising the target sum above the midpoint of 403
saves one verification unit per increment and increases expected
signing time.

Assuming independent uniform challenge hashes, the probability that one
trial succeeds is the coefficient of degree 543 in
`(1 + x + … + x^31)^26` divided by `2^130`. The mean is approximately
10,408 trials per signature. Individual signing times vary. Alternative
digit sums and zero-suffix constructions trade signing effort for witness
size. [Parameter study](compact-wots-study.md)

## Security Considerations

A one-time signer discloses one state on each addressed chain. Advancing
those states alone cannot produce the earlier state needed for a
different accepted digit string. This property relies on one-time key
use and authenticating the ordered endpoint commitment. Two signatures
can disclose different positions on the same chain.

The full 32-byte transaction digest enters the challenge hash. Its
130 challenge bits and the 16-byte chain states govern distinct
security bounds. A changed spend that reproduces the signed digit string
can reuse its chain states. Choosing the randomizer privately after
fixing the digest prevents a requester from preselecting the signer’s
challenge salt. Consensus checks the resulting sum and signature. It
cannot verify randomizer generation or key retirement.

Concrete security also depends on the addressed chain function, the
randomized challenge, the transaction and Merkle commitments, and the
number of keys exposed. The constant-sum argument gives no concrete
multi-key or quantum security-category bound for these parameters.
[SPHINCS+C, §3 and Appendix B](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf)

## Backward Compatibility

Spending through this template requires activation of P2MR and the
register leaf. The leaf version and work tariff used here are provisional.
The template defines an application of that leaf with its own signing
format.

## Verification

The general Register Script verifier equivalence theorem applies to
the 93-byte Winternitz program. Lean replays the published signed
spends and checks their work receipts. The application tests also
reconstruct the commitment independently and check rejection of
altered witnesses and an incorrect digit sum. The one-time security
argument assumes the wallet retires each key after use. The
interpreter theorem covers validation of individual spends.
[Interpreter theorem](register-script.md#verification) ·
[Lean spend replay](lean/check_spends.py) · [Winternitz tests](demo/test_compact_wots.py)

## Test Vector and Reference Implementation

The `"13"` entry of the signed-vector file uses the program and commitment
printed above. Its public seed is `1cd94f73fd3aca398d8014a35a919c4d`.
The sibling of the selected leaf is the standard 199-byte verifier for
FIPS public key `66fa1856f6acfdf29fbe2db6daa20c4a54da294848e6acb00e438458615eae25`.
The transaction digest is
`ba6b67cc2c0754e5dcd7ef42daa4046d86b279ab74f8578677dd10fc06c8f732`.
The witness serializes to 580 bytes with SHA-256 digest
`0acb81ef72a013265711f364ab11e95910e56723b36813de63e8d7ef659a5e18`.

Run `python3 demo/compact_wots.py` from the repository
root to replay the vector. The reference signer reserves each key in
memory for the lifetime of one process. Wallets implementing this
draft need durable retirement across restarts.
[Signed vector](demo/vectors/compact_wots_spends.json) ·
[Signer, compiler and verifier](demo/compact_wots.py) ·
[Script listing and spend tests](demo/test_compact_wots.py)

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

A fresh Winternitz key gives a wallet one signing opportunity and a
**573-byte** P2MR witness at depth one. The wallet must retire the key
before signing, even if the transaction never confirms. The signer
searches for a challenge with a fixed digit sum, so the 86-byte program
checks every valid 432-byte signature in exactly 263 chain steps.
[Register Script](register-script.md)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

Committing to one fresh key saves the proof that a signing key belongs
to a tree. Searching for the required digit sum also saves the separate
checksum chains in the signature. Under the uniform challenge model,
the signer needs about 10,408 randomizer trials on average. A wallet
that may need to sign a replacement can fund a separate leaf with a
reusable key in the same output.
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
and committed program with the unset position `0xffffffff`. Reserve the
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
provisional register leaf version `da`, its TapLeaf hash is
`TaggedHash("TapLeaf", 0xda || 0x56 || program)`. Replace byte
offsets **54 through 85 inclusive** in the listing with the raw
32-byte `Q` for the output. Offsets start at zero. All other bytes
are fixed.

```text
01 10 1a                 # memory region 0: 26 fixed 16-byte slots, zero routines
00 10                    # READ r0, 16-byte public seed
01 10                    # READ r1, 16-byte randomizer
d2 00                    # SIGHASH r2, DEFAULT
13 b0 12 1d 00 01 02     # HASH r3, first 17 bytes of H(02 || p || P || R || M)
93 68 cc                 # DIGITS r3, 26 consecutive five-bit digits
a4 83 01                 # REDUCE L1 r4, sum of digits as two little-endian bytes
c4 82 1f 02              # VERIFY_EQUAL r4, 543
65 03 10 1d 00           # JOIN r5, 00 || p || P
50 19 0c                 # REPEAT 25, 12-byte body
36 df 30                 #   SLICE r6, d[i]
07 10                    #   READ r7, 16-byte state
ef a7 06 1f 0f 05 30     #   CHAIN to step 31 with prefix r5 || i, push endpoint
17 9f 11 1d 00 99        # HASH r7, H(01 || p || P || 26 endpoints)
c7 a0                    # VERIFY_EQUAL r7, following 32-byte Q
c6 41 bc ba 04 49 48 b9 c4 0c 54 e1 36 ea ef 8f
6c 5a c3 5c 74 9b 6f 13 40 9e ed d7 c4 7b c6 90
```

### Witness and work

Place `P || signature` in one 448-byte witness item, followed by the program,
control block and optional annex as specified by Register Script.
[Register witness and execution](register-script.md#entry-and-exit)

| Depth-one witness field | Serialized bytes |
| --- | ---: |
| Witness element count | 1 |
| Stream item, including its three-byte length | 451 |
| Program, including its length prefix | 87 |
| Control block, including its length prefix | 34 |
| Total without annex | **573** |

Entry and fixed instructions cost 315 ticks. Every accepting spend
executes `26 × 31 − 543 = 263` single-block rounds. Each two-segment
chain adds `floor((r + 2) / 4)` ticks for repeated visits at length
`r`. The total is at most `315 + 263 + floor((263+52)/4) = 656`
ticks. The signed example uses 647 ticks of its 737-CU default
allowance (2,948 ticks).
[Work accounting](register-script.md#work-accounting)

### Key retirement

Allocate each one-time key to exactly one output. Before signing, the
signer MUST save a durable record that retires the key. Retire it on all
devices, and keep it retired when restoring from backup. Reserve the
key atomically so two concurrent requests or retries cannot both sign.
The key stays retired if the signer crashes after reservation.

A wallet may resend a saved copy of the identical signed spend. It MUST
NOT sign again with that key, including to replace a transaction, change
the annex or fee, or respond to a reorganization. Use a fresh receiving
address for every deposit.

Sharing conflicting signatures can expose multiple values from one
hash chain before any transaction confirms. Retire the key at signing
time. A separately authorized recovery branch can spend an output that
remains unspent. [RFC 8391, §3.1](https://www.rfc-editor.org/rfc/rfc8391#section-3.1) ·
[Two-branch signing state](p2mr-hybrid-signatures.md#one-time-signing-state)

## Rationale

The 26 five-bit digits occupy 130 bits. The program requests 17 digest
bytes and reads only the first 130 bits. Its 26 fixed 16-byte slots
hold exactly one endpoint per chain. The final hash consumes them in
chain order, so the verifier need not concatenate them in a register.

Two distinct accepted digit strings have the same sum. At least one
component must decrease to get from the first string to the second.
This gives the verifier a fixed number of steps and lets the signature
omit separate checksum chains. The specified sum of 543 leaves at least 2,292
ticks available. Even the maximum of 806 rounds would fit the
depth-one witness. Raising the target sum above the midpoint of 403
removes one chain round per increment and increases expected signing
time. The segment charge also depends on how the rounds are distributed.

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

The native and reference tests reconstruct the commitment and reject
altered witnesses and incorrect digit sums. The signed-spend replay
checks the program, verdict and work counters across implementations.
Key retirement remains a wallet requirement.
[Interpreter and receipt checks](lean/README.md#replay-current-spend-fixtures) ·
[Winternitz tests](demo/test_compact_wots.py)

## Test Vector and Reference Implementation

The signed vector uses the program and commitment
printed above. Its public seed is `43f3c304cafe4847c59e5fa751a9ff26`.
The sibling of the selected leaf is the standard 157-byte verifier for
FIPS public key `66fa1856f6acfdf29fbe2db6daa20c4a54da294848e6acb00e438458615eae25`.
The transaction digest is
`cb48a4f7b9cae0f2aed584118ab084d4757b758209b5b3145ed74c47a603cc23`.
The witness serializes to 573 bytes with SHA-256 digest
`937aeef1b60a3f7d3a7f15199881e03ea90bff830954bdfdf7e2a48b6a4bea43`.

Run `python3 demo/compact_wots.py` from the repository
root to replay the vector. The reference signer reserves each key in
memory for the lifetime of one process. Wallets implementing this
draft need durable retirement across restarts.
[Signed vector](demo/vectors/compact_wots_deque_spend.json) ·
[Signer, compiler and verifier](demo/compact_wots.py) ·
[Script listing and spend tests](demo/test_compact_wots.py)

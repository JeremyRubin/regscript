# Reproducing the P2MR signature spends

Run these commands from the root of the BIPs checkout. The recorded spends
use Python's standard library and the repository's BIP 340 reference. The
full test suite also uses RIPEMD-160 through `hashlib`. Python 3.13 and
3.14 have been tested. Replay runs offline using the public keys, signatures
and fixed transaction parameters in this checkout. [Transaction fixture](fips205_spend.py)

```sh
python3 bip-pq-suite/demo/register_stream.py --bip
python3 bip-pq-suite/demo/compact_slh_signatures.py
python3 bip-pq-suite/demo/compact_wots.py
python3 bip-pq-suite/demo/p2mr_hybrid_signatures.py
python3 bip-pq-suite/demo/wct_compact.py
python3 bip-pq-suite/demo/wct_compact.py --radix128
python3 bip-pq-suite/demo/wct_fast.py
python3 bip-pq-suite/demo/wct_fast.py --cold-sign
python3 bip-pq-suite/demo/yukon_wct.py
python3 bip-pq-suite/demo/yukon_portable.py
python3 bip-pq-suite/demo/yukon_register.py
python3 bip-pq-suite/demo/layered_ring.py
python3 bip-pq-suite/demo/finney_spend.py
```

| Command | What the replay checks |
| --- | --- |
| `register_stream.py --bip` | Compiles the committed 199 bytes, recomputes the input sighash, verifies the standard SLH-DSA signature using a separate Python implementation, runs the register VM and compares the serialized witness hash and work counters |
| `compact_slh_signatures.py` | Executes the certified-directory verifier and expands the 7,440-byte signature with its selected certificate into a valid 7,856-byte standard signature |
| `compact_wots.py` | Recomputes the 26 chain endpoints and executes the 93-byte verifier on the 580-byte spend. Add `--study` to replay the 516-byte radix-64 spend. |
| `p2mr_hybrid_signatures.py` | Checks two signed witnesses for the same transaction and spent output, one through the compact Winternitz leaf and one through the standard SLH-DSA leaf |
| `wct_compact.py` | Checks the 2,520-byte signature in a 2,874-byte P2MR self-transfer and reproduces its wtxid and validation cost |
| `wct_compact.py --radix128` | Checks the 2,424-byte signature in the 2,778-byte self-transfer |
| `wct_fast.py` | Checks the 3,468-byte signature against its 16-byte key and reproduces the 3,848-byte P2MR self-transfer |
| `wct_fast.py --cold-sign` | Replays the 4,342-byte radix-32 transaction and checks the key generation and signing counts. Add `--generate` to rebuild it from the public test master. |
| `yukon_wct.py` | Executes a 3,351-byte witness with no annex and reproduces the full 3,447-byte P2MR self-transfer and its wtxid |
| `yukon_portable.py` | Verifies a 4,545-byte FORS and fixed-sum hypertree spend using 3,073 work units |
| `yukon_register.py` | Replays the original 7,410-byte guarded graph spend, including its 3,897-byte annex |
| `layered_ring.py` | Replays the RING BIP's 589-byte verifier, 2,526-byte signature and 3,156-byte annex-free witness. Add `--generate` to regenerate the signed transaction. |
| `layered_ring.py --profile two-layer` | Replays the earlier 696-byte verifier. The study also includes the three-layer `radix16` and `reference` profiles. |
| `shrincs_spend.py` | Verifies both signed SHRINCS spending paths against the same P2MR output and checks the serialized transactions against the offline vectors. [SHRINCS BIP](../shrincs-signatures.md) |
| `python3 -m curves.run default-p521` (from `bip-pq-suite/demo`) | Verifies the 628-WU P-521 spend on the default curve. [Named and explicit curve spends](../register-curves.md#reference-implementation-and-test-vectors) |
| `finney_spend.py` | Rebuilds the key-specific tables and verifies a Finney-384 Schnorr self-transfer with two tagged SHA-256 challenge hashes. Add `--generate` to regenerate the signature and annex. [Signature profile and spend measurements](../studies/finney384.md) |

The unpadded FIPS example should report **199 program bytes, 8,222
witness bytes, 871 dispatched instructions and 5,880 work units**.
Its input receives 8,793 units and finishes with 2,913.
The earlier signed example with an annex uses 5,868 work units on its
14,914-byte witness under the current tariff. The model constructs
the transaction and spent-output context locally. These spends exercise
the proposed leaf in the Python interpreter. [Published vector](vectors/fips205_scalar_199_spend.json) · [Application draft](../slh-dsa-sha2-128s-script.md)

Recorded application spends and conformance samples are in [vectors](vectors/).
The signed annexes in earlier vectors remain part of their transaction
digests. For example, the guarded graph's archived spend has a
7,410-byte witness. A newly signed spend needs only 4,431 bytes under
the current allowance. Earlier verifier layouts have their own
[study vectors](vectors/studies/).

## Tests and interoperability

```sh
python3 -m unittest discover -s bip-pq-suite/demo
```

The tests check the hex listings in the drafts, all 512 directory
certificates, policy composition and invalid witnesses. The delegation
test reads the signed transaction from its draft and checks earlier-input
authorization. [Delegation test](test_delegation.py)

To run the signed timelock examples, use
`python3 -m unittest discover -s bip-pq-suite/demo -p test_register_policy.py`.
The FIPS spends set an absolute block height or Unix timestamp. The
Schnorr recovery spends set a relative delay of two blocks or two
512-second intervals. Their recovery branch loads secp256k1 by ID,
computes the transaction digest with `SIGHASH` and verifies its signature
with `BIP340SCHNORR`. Each example also signs a transaction whose lock
falls short of the required value and checks that the VM rejects it.
[Timelock programs and witness sizes](../register-script.md#signed-spending-policy-examples)

Fresh SLH-DSA
signatures and an additional verification of NIST samples use the
`openssl` executable with `SLH-DSA-SHA2-128s` enabled (OpenSSL 3.5 or
later). `openssl list -signature-algorithms` shows the available algorithms.
Tests needing this provider report a skip when it is unavailable. The
Python verifier still checks both NIST samples. The Schnorr tests load
`bip-0340/reference.py` from the same checkout. [OpenSSL provider documentation](https://docs.openssl.org/3.5/man7/EVP_SIGNATURE-SLH-DSA/) · [BIP 340 code and licenses](../../bip-0340.mediawiki#test-vectors-and-reference-code)

The SLH-DSA verification samples come from the US National Institute of
Standards and Technology. The fixture extracts cases 256 (invalid) and 258
(valid) from ACVP vector set 53, group 19. It combines NIST's original
inputs with their published expected results and records both Git blob
hashes. The cases exercise the Pure external signature interface with
NIST's messages and contexts. The Bitcoin spend fixtures use a 32-byte
TapSighash and the context `Bitcoin/P2MR/SLH-DSA-SHA2-128s`.
[NIST fixture and source revisions](vectors/fips205_acvp_sha2_128s.json) · [NIST notice](vectors/NIST-ACVP-NOTICE.txt) · [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

## Replaying the certified Yukon entry

The promoted 2,844-byte SHRINCSPL-US submission by `ercumentyildirim`
includes RV64 programs for key generation, signing and verification.
To reproduce the Bitcoin fixture, run the following from the BIPs root
using a fresh checkout path. An existing checkout at the pinned
revision also works. [Accepted submission](https://www.yukon.org/api/submissions/ecd2db1d-8d63-4042-af66-69ecb5fa5c09) ·
[Exact submitted source](https://github.com/Layr-Labs/shrincs.golf/tree/c6b04585b21696b6c6e74b82d114a3bcd08c503d/submission)

```sh
git clone --filter=blob:none --no-checkout https://github.com/Layr-Labs/shrincs.golf.git /tmp/shrincs-golf-2844
git -C /tmp/shrincs-golf-2844 checkout --detach c6b04585b21696b6c6e74b82d114a3bcd08c503d
python3 bip-pq-suite/demo/replay_yukon_images.py --upstream /tmp/shrincs-golf-2844
```

The replay reconstructs the pinned images, starts each stage in fresh
memory and answers the ideal-oracle requests with SHA-256 of their
exact bytes. From the public test secret `000102…1f` it derives the
16-byte key, signs the transaction digest, compares all 2,844 bytes
to the fixture, and runs the submitted verifier.

| Stage | SHA-256 calls | Yukon 64-byte request blocks | RV64 cycles |
| --- | ---: | ---: | ---: |
| Key generation | 353,791 | 355,071 | 58,835,000 |
| Signing | 3,523,167 | 3,537,252 | 596,362,197 |
| Verification | 2,312 | 2,332 | 463,900 |

These are measurements on one transaction digest. The upstream Linux
harness checks the general work, correctness and security claims in
the Lean certificate. The transaction digest comes from a Schnorr leaf.
The independent Python verifier also reproduces the RV64 verifier’s
complete request transcript for this fixture. [Bitcoin fixture test](test_yukon_reference.py) ·
[Register port costs](../yukon-register-signatures.md#what-an-exact-port-costs) ·
[Official certificate check](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/README.md#development-checks)

## Regenerating the fast WCT vector

The grouped WCT signer builds the funding key, a group of 64 forests, and all
three upper authentication paths from the fixture master. The
key-generation test counts every padded SHA-256 block, including the two
hashes inside each HMAC. [Grouped WCT draft](../fast-wct-signatures.md) ·
[Funding-key and signature tests](test_wct_fast.py)

```sh
python3 bip-pq-suite/demo/wct_fast.py --generate > /tmp/wct_fast_spend.json
cmp /tmp/wct_fast_spend.json bip-pq-suite/demo/vectors/wct_fast_spend.json
python3 -m unittest discover -s bip-pq-suite/demo -p 'test_wct_fast.py'
```

To parallelize signing, compile the same native tree builder used by
the two-layer profile. The byte-for-byte comparison checks the native
output against the published fixture. [Tree builder](wct_tree.c)

```sh
cc -O3 -std=c11 -pthread bip-pq-suite/demo/wct_tree.c \
    $(pkg-config --cflags --libs libcrypto) -o /tmp/wct_tree
python3 bip-pq-suite/demo/wct_fast.py --tree-builder /tmp/wct_tree > /tmp/wct_fast_spend.json
cmp /tmp/wct_fast_spend.json bip-pq-suite/demo/vectors/wct_fast_spend.json
WCT_TREE=/tmp/wct_tree python3 -m unittest discover -s bip-pq-suite/demo -p 'test_wct_fast.py'
```

## Regenerating the two-layer WCT vector

To derive the funding key and sign the transaction again, build the offline
tree generator with a C11 compiler, pthreads and OpenSSL libcrypto. Each
full height-21 tree computes 2,906,652,672 chain steps. The signer
constructs two such trees and searches for each signature counter. Replay
of the published vector uses Python alone. The master secret in the fixture
is public test data. [Tree builder](wct_tree.c) · [Signature parameters](../yukon-register-signatures.md#compact-winternitz-code-tree-profile)

```sh
cc -O3 -std=c11 -pthread bip-pq-suite/demo/wct_tree.c \
    $(pkg-config --cflags --libs libcrypto) -o /tmp/wct_tree
python3 bip-pq-suite/demo/wct_compact.py --tree-builder /tmp/wct_tree > /tmp/wct_compact_spend.json
cmp /tmp/wct_compact_spend.json bip-pq-suite/demo/vectors/wct_compact_spend.json
python3 bip-pq-suite/demo/wct_compact.py --radix128 --tree-builder /tmp/wct_tree > /tmp/wct_compact_radix128_spend.json
cmp /tmp/wct_compact_radix128_spend.json bip-pq-suite/demo/vectors/wct_compact_radix128_spend.json
WCT_TREE=/tmp/wct_tree python3 -m unittest discover -s bip-pq-suite/demo -p test_wct_compact.py
```

## Further experiments

`compact_wots.py --study` and `golf_wots.py` replay the compact Winternitz study's
signed spends. `time_signed_validation.py` times the published inputs in
the Python VM. `compare_*` and the earlier stack, register and vector
layouts reproduce the design comparisons. [Compact Winternitz results](../compact-wots-study.md) · [Validation measurements](../validation-dos-audit.md) · [Design studies](../studies/README.md)

For fresh signatures, `register_stream.py --sign-stack` signs and measures
two layouts using a new SLH-DSA key. `compact_slh_signatures.py --sign`
enrolls a fresh directory before signing. Both use the OpenSSL CLI.
`golf_wots.py --sign 27`, `--sign 28` and `--sign 29` run randomized
searches with substantially different expected costs. A POSIX system
with a C11 compiler, pthreads and OpenSSL development headers can use
`--nonce-search /path/to/wots_nonce_search` to accelerate that search.
Replay uses the nonce already recorded in the fixture. [Nonce search source](wots_nonce_search.c) · [Signing cost](../compact-wots-study.md#omitting-zero-digits)

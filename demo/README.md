# Reproducing the P2MR signature spends

To check a signed spend yourself, run one of these commands from the
repository root. Replay works offline with the keys, signatures, and
transactions in this checkout. It uses Python’s standard library and
the bundled BIP 340 reference. The full suite also needs RIPEMD-160 in
`hashlib`. The replays have been tested with Python 3.13 and 3.14.
[Example transaction](fips205_spend.py)

```sh
python3 demo/register_stream.py --bip
python3 demo/compact_wots.py
python3 demo/p2mr_hybrid_signatures.py
python3 demo/deque_signatures.py
```

| Command | What the replay checks |
| --- | --- |
| `register_stream.py --bip` | Compiles the committed 197 bytes, recomputes the input sighash, verifies the standard SLH-DSA signature using a separate Python implementation, runs the register VM and compares the serialized witness hash and work counters |
| `compact_wots.py` | Recomputes the 26 chain endpoints and executes the 97-byte verifier on the 584-byte witness |
| `p2mr_hybrid_signatures.py` | Checks two signed witnesses for the same transaction and spent output, one through the compact Winternitz leaf and one through the standard SLH-DSA leaf |
| `deque_signatures.py` | Reconstructs the 19 signed application witnesses, compares each serialized witness hash, then executes the declared-bank program. Prints the example name, program bytes, witness-stream bytes and work spent. |

Run `python3 demo/deque_signatures.py --transport` to measure the bytes
sent in the witness. The script builds the 4HALF encoder with a C++
compiler and checks that each selected encoding has enough work budget.
The report marks five witnesses `4h` and the other fourteen `raw`.
[4HALF wire format](../p2mr-program-compression.md)

Pass one or more fixture names to select examples, such as
`python3 demo/deque_signatures.py yukon-graph yukon-fors`.

| Fixture names | Signed examples |
| --- | --- |
| `compact-slh` | The VM verifies the 7,440-byte certified-directory signature. The replay also reconstructs and verifies the 7,856-byte standard signature using its certificate. |
| `wots-04`, `wots-05`, `wots-08`, `wots-0c`, `wots-0e`, `wots-27`, `wots-28`, `wots-29` | Eight compact and short Winternitz profiles. |
| `wct`, `wct-radix64`, `wct5`, `wct-fast`, `wct-cold` | The radix-128, radix-64, five-layer, grouped and cold-sign Winternitz code trees. |
| `yukon-graph`, `yukon-fors` | The annex-free graph witness occupies 3,515 bytes and spends 5,633 ticks. The FORS witness occupies 4,549 bytes and spends 3,595 ticks. |
| `ring` | The 598-byte RING verifier checks a 2,526-byte signature in a 3,165-byte witness. |
| `shrincs-stateful`, `shrincs-stateless` | The stateful and fallback leaves spend the same P2MR output with witnesses of 937 and 6,051 bytes. |

The unpadded FIPS example reports **197 program bytes, 8,220 witness
bytes, 871 dispatched instructions and 8,731 ticks**. Its input
receives 33,536 ticks and finishes with 24,805. The example signed
with a 6,689-byte annex uses 8,688 ticks on its 14,912-byte witness.
Both transactions use the same public key and declared bank of 35 endpoints.
[Published vector](vectors/fips205_deque_spend.json) · [Application draft](../slh-dsa-sha2-128s-script.md)

The application fixtures commit to the declared-bank leaf version `0xda`.
The original per-scheme drivers reproduce archived spends with their own
commitments and signatures. For example, `python3 demo/yukon_register.py`
replays the 7,410-byte graph witness signed with a 3,897-byte annex.
`python3 demo/finney_spend.py` runs the earlier Finney-384 spend. The
Finney ring study replays the declared-bank layouts.
[Application vectors](vectors/deque/) · [Historical study vectors](vectors/studies/) · [Finney ring replay](../studies/finney-ring/deque_replay.py)

## Tests and interoperability

```sh
python3 -m unittest discover -s demo
```

Give `verify_register_transaction` the inputs in transaction order and
the block’s remaining compute units (CU). For each declared-bank input,
provide the witness items. For other inputs, provide the serialized
witness size. The host checks the raw or compressed program commitment,
reserves CU, and runs the participating inputs with one shared budget.
The returned block balance charges the full reservation. The signed FIPS
test spends the same output with both raw and compressed programs.
[Transaction entry](register_validation.py) · [Mixed-input tests](test_register_validation.py)

The tests check the hex listings in the drafts, all 512 directory
certificates, policy composition and invalid witnesses. The delegation
test reads the signed transaction from its draft and checks earlier-input
authorization. [Delegation test](test_delegation.py)

To run the signed timelock examples, use
`python3 -m unittest discover -s demo -p test_register_policy.py`.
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
the bundled BIP 340 reference implementation. [OpenSSL provider documentation](https://docs.openssl.org/3.5/man7/EVP_SIGNATURE-SLH-DSA/) · [BIP 340 reference and license](vendor/bip-0340/README.md)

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
python3 demo/replay_yukon_images.py --upstream /tmp/shrincs-golf-2844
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

These commands reproduce the historical flat-leaf signing benchmark.
The grouped WCT signer builds the funding key, a group of 64 forests, and all
three upper authentication paths from the fixture master. The
key-generation test counts every padded SHA-256 block, including the two
hashes inside each HMAC. [Grouped WCT draft](../fast-wct-signatures.md) ·
[Funding-key and signature tests](test_wct_fast.py)

```sh
python3 demo/wct_fast.py --generate > /tmp/wct_fast_spend.json
cmp /tmp/wct_fast_spend.json demo/vectors/wct_fast_spend.json
python3 -m unittest discover -s demo -p 'test_wct_fast.py'
```

To parallelize signing, compile the same native tree builder used by
the two-layer profile. The byte-for-byte comparison checks the native
output against the published fixture. [Tree builder](wct_tree.c)

```sh
cc -O3 -std=c11 -pthread demo/wct_tree.c \
    $(pkg-config --cflags --libs libcrypto) -o /tmp/wct_tree
python3 demo/wct_fast.py --tree-builder /tmp/wct_tree > /tmp/wct_fast_spend.json
cmp /tmp/wct_fast_spend.json demo/vectors/wct_fast_spend.json
WCT_TREE=/tmp/wct_tree python3 -m unittest discover -s demo -p 'test_wct_fast.py'
```

## Regenerating the two-layer WCT vector

To derive the funding key and sign the historical flat-leaf transaction again, build the offline
tree generator with a C11 compiler, pthreads and OpenSSL libcrypto. Each
full height-21 tree computes 2,906,652,672 chain steps. The signer
constructs two such trees and searches for each signature counter. Replay
of the published vector uses Python alone. The master secret in the fixture
is public test data. [Tree builder](wct_tree.c) · [Signature parameters](../yukon-register-signatures.md#compact-winternitz-code-tree-profile)

```sh
cc -O3 -std=c11 -pthread demo/wct_tree.c \
    $(pkg-config --cflags --libs libcrypto) -o /tmp/wct_tree
python3 demo/wct_compact.py --tree-builder /tmp/wct_tree > /tmp/wct_compact_spend.json
cmp /tmp/wct_compact_spend.json demo/vectors/wct_compact_spend.json
python3 demo/wct_compact.py --radix128 --tree-builder /tmp/wct_tree > /tmp/wct_compact_radix128_spend.json
cmp /tmp/wct_compact_radix128_spend.json demo/vectors/wct_compact_radix128_spend.json
WCT_TREE=/tmp/wct_tree python3 -m unittest discover -s demo -p test_wct_compact.py
```

## Further experiments

`compact_wots.py --study` and `golf_wots.py` replay the historical compact Winternitz study's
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

### SQIsign and isogeny arithmetic

For a fixed public key, the fastest challenge-kernel example uses eight
authenticated point lookups and checks an affine slope for each addition.
It takes 52,758 ticks on the signed fixture. This command also writes the
RegScript listing. [Stock VM speed and witness-size comparisons](sqisign/cost.md#stock-vm-optimizations-for-the-challenge-kernel)

```sh
python3 demo/sqisign/window_ladder.py --bits 16 --runs 21 --export build/sqisign/ladder/window-16.reg
```

To inspect SQIsign written for RegScript, run the signed fixture’s
three-point ladder. This translates the upstream C field formula into
a repeated `BATCH` and exports assembly annotated with each field call.
The six-limb program uses 865 tagged 4HALF bytes and 2,714,883 ticks.
[Native execution and ISA measurements](sqisign/cost.md#native-regscript-and-the-instruction-set)

```sh
python3 demo/sqisign/native_ladder.py --export build/sqisign/ladder
```

Run a complete **SQIsign v3 Level I** signature check in the native RegScript
interpreter from the repository root. The signed fixture uses a benchmark-only
work allowance. Replay requires Python 3 and a C compiler.

```sh
python3 demo/sqisign/benchmark.py
```

The signed spend took a median of 35.20 seconds over three runs on an arm64 Mac. Its 200-byte
signature and 47,990-byte tagged 4HALF program occupy a 48,229-byte
depth-one witness. Use `--checks` for the altered transaction, signature
and block-limit runs. Use `--export build/sqisign/spend` with Node.js
installed to inspect the RegScript assembly, decoded bytes and serialized
transaction. [Execution receipt, scope and rebuild instructions](sqisign/cost.md#complete-signed-spend)

The native example signs a 32-byte transaction digest with the SQIsign
NIST v3 Level I reference library, verifies the detached signature, and
checks rejection after changing the digest. Run from the repository root
with CMake, a C compiler and GMP installed.

```sh
git clone --depth 1 --branch nist-v3 https://github.com/SQISign/the-sqisign.git build/the-sqisign
cmake -S demo/sqisign -B build/sqisign-example -DSQISIGN_SOURCE="$PWD/build/the-sqisign" -DCMAKE_BUILD_TYPE=Release
cmake --build build/sqisign-example --target sqisign_example
python3 -c 'import json, sys; v = json.load(open("demo/vectors/fips205_deque_spend.json")); sys.stdout.buffer.write(bytes.fromhex(v["unpadded"]["sighash_hex"]))' | build/sqisign-example/sqisign_example
```

The example borrows the digest from a signed fixture. SQIsign verification
runs on the host. The fixture's on-chain authorization remains SLH-DSA.
The public key and detached signature are 83 and 200 bytes respectively.

[Two-isogeny assembly](sqisign/two_isogeny.reg) demonstrates the arithmetic
available inside RegScript. For the curve *y² = x³ + x* over F₇, the kernel
generated by (0,0) gives the quotient *y² = x³ − 4x*. The assembly evaluates
the projective x-coordinate map on supplied representatives. Try stream
`0301000000000000000a0000000000000003` in the playground: input (3:1)
maps to (10:3), which represents x = 1 in F₇. Both infinity (1:0) and
the kernel point (0:1) map to infinity. This arithmetic example assumes
valid input coordinates.

The Level I RegScript components use the full SQIsign field to replay
a doubling and a degree-four isogeny from official known-answer vector zero.
A separate RegScript program checks the SHAKE256 challenge transcript. The
direct reference port exceeds the block work budget before completing the
signature check. The component replays compare raw and tagged 4HALF sizes
and report the execution charges. [Measurements and replay commands](sqisign/cost.md)

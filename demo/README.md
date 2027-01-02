# Reproducing the P2MR signature spends

To check a signed spend yourself, run one of these commands from the
repository root. Replay works offline with the keys, signatures, and
transactions in this checkout. It uses Python’s standard library and
the bundled BIP 340 reference. The full suite also needs RIPEMD-160 in
`hashlib` and the transport tools described below.
[Example transaction](fips205_spend.py)

```sh
python3 demo/register_stream.py --bip
python3 demo/compact_wots.py
python3 demo/p2mr_hybrid_signatures.py
python3 demo/deque_signatures.py
```

| Command | What the replay checks |
| --- | --- |
| `register_stream.py --bip` | Compiles the committed 157 bytes, recomputes the input sighash, verifies the standard SLH-DSA signature using a separate Python implementation, runs the register VM and compares the serialized witness hash and work counters |
| `compact_wots.py` | Recomputes the 26 chain endpoints and executes the 86-byte verifier on the 573-byte witness |
| `p2mr_hybrid_signatures.py` | Checks two signed witnesses for the same transaction and spent output, one through the compact Winternitz leaf and one through the standard SLH-DSA leaf |
| `deque_signatures.py` | Reconstructs the 19 signed application witnesses, compares each serialized witness hash, then executes the RegScript program. Prints the example name, program bytes, witness-stream bytes and work spent. |

Run `python3 demo/deque_signatures.py --transport` to measure the bytes
sent in the witness. Use Python 3.14 with `compression.zstd` and a C11
compiler (`CC`, default `cc`). The encoder uses libzstd 1.5.7 for the
published byte counts. The host builds the C decoder in a temporary
directory and checks the selected witness against its physical budget.
Seven examples use `zstd` and twelve stay `raw`.
[Wire format](../p2mr-program-compression.md) ·
[Reference host](p2mr_transport.py) · [Decoder](../p2mr-program-compression/z16.c)

Pass one or more fixture names to select examples, such as
`python3 demo/deque_signatures.py yukon-graph yukon-fors`.

| Fixture names | Signed examples |
| --- | --- |
| `compact-slh` | The VM verifies the 7,440-byte certified-directory signature. The replay also reconstructs and verifies the 7,856-byte standard signature using its certificate. |
| `wots-04`, `wots-05`, `wots-08`, `wots-0c`, `wots-0e`, `wots-27`, `wots-28`, `wots-29` | Eight compact and short Winternitz profiles. |
| `wct`, `wct-radix64`, `wct5`, `wct-fast`, `wct-cold` | The radix-128, radix-64, five-layer, grouped and cold-sign Winternitz code trees. |
| `yukon-graph`, `yukon-fors` | The annex-free graph witness occupies 3,470 bytes and spends 5,377 ticks. The FORS witness occupies 4,526 bytes and spends 3,503 ticks. |
| `ring` | The 532-byte RING verifier checks a 2,526-byte signature in a 3,099-byte raw witness or a 3,091-byte compact witness. |
| `shrincs-stateful`, `shrincs-stateless` | The stateful and fallback leaves spend the same P2MR output with witnesses of 879 and 5,998 bytes. Each leaf embeds the `bitcoin0` context and fixes the signature indicator (`f7` or `ff`). |

The unpadded FIPS example reports **157 program bytes, 8,052 witness
bytes, 392 dispatched instructions and 8,007 ticks**. Its input
receives 32,864 ticks and finishes with 24,857. The example signed
with a 6,689-byte annex uses 7,450 ticks on its 14,744-byte witness.
Both transactions use the same public key and the default memory layout.
[Published vector](vectors/fips205_deque_spend.json) · [Application draft](../slh-dsa-sha2-128s-script.md)

The application fixtures commit to the RegScript leaf version `0xda`.
The original per-scheme drivers reproduce archived spends with their own
commitments and signatures. For example, `python3 demo/yukon_register.py`
replays the 7,410-byte graph witness signed with a 3,897-byte annex.
`python3 demo/finney_spend.py` runs the earlier Finney-384 spend. The
Finney ring study replays the layouts with explicit memory declarations.
[Application vectors](vectors/deque/) · [Historical study vectors](vectors/studies/) · [Finney ring replay](../studies/finney-ring/deque_replay.py)

## Standalone compact Zstd encoder

[basic_zstd.py](basic_zstd.py) can build a program item using Python's
standard library alone, without `compression.zstd`, libzstd or a compiler.
Try the [resident example](../p2mr-program-compression.md) from the
repository root.

```sh
PYTHONPATH=demo python3 - <<'PY'
from basic_zstd import encode_program

program = bytes.fromhex("767e") * 20 + b"\x51"
item = encode_program(program)
assert item.hex() == "042918767e5101007b1c16"
PY
```

The encoder greedily matches repeated strings of five or more bytes,
uses raw or run-length literals and writes sequences with Zstd's
predefined tables. Up to 128 KiB it searches the entire decoded prefix.
For larger programs it starts a fresh block on each 2 KiB page. This
gives up matches across pages so compression never needs an older slot.
For a RegScript spend, pass an empty `plans` dictionary to
`verify_register_transaction` on the raw transaction, then call
`encode_program(program, plan=plans.get(input_index))`. Omitting the
plan assumes forward-only execution.

The result includes the selector and any schedule. Use raw bytes if
the encoder returns `None` (no savings or no fit). Recheck the whole
transaction with the chosen item, including the 16× expansion limit
against the actual serialized input witness size. The standalone
encoder is opt-in. Relay still uses the libzstd candidate from
[p2mr_transport.py](p2mr_transport.py).

### Can every spend use the same tape?

[`analyze_schedule(program)`](program_schedule.py) checks the decoded
RegScript leaf. Its default scope is execution only, which also suffices
for the independent-page encoder above. A **yes** supplies one tape for
all successful executions. Resident programs use the empty tape.
An **uncertain** result identifies a possible conflict or analysis limit.
It can include unreachable paths. Supply up to 64 authenticated raw
single-input spends as `examples=(input_a, input_b)` to prove a **no**.
The analyzer replays them and reports the arrival and 64 older pages
that must coexist. Each spend may still fit with its own tape.

Use `analyze_zstd(program, examples=...)` to include the stock encoder’s
match sources. Read `.schedule` for the same diagnostic and `.encoded_size`
for the complete item length. If there is no compact candidate, the size
is `None` and the scope is execution only. The helper offers an `.item`
only for a **yes** that is strictly shorter than raw. It decodes that
item again to check the replacement. Check the actual transaction’s
expansion limit, budget and commitments before using it.

For other fixed blocks, pass the inclusive last uses from `z16_plan`
as `match_expiry` to `analyze_schedule`. The
[proof and limits](../lean/README.md#one-tape-for-all-spends) explain
why changing only the tape cannot change the length.

### Searching for a schedulable alternative

Keep the verdict for the original program. A **no** identifies a
demonstrated conflict. An **uncertain** can reflect a conservative
estimate. Either can have a working alternative. To search, pass the
result of `analyze_schedule` or the `.schedule` from `analyze_zstd` to
[`analyze_for_alternative`](program_alternatives.py).

```python
from program_alternatives import analyze_for_alternative
from program_schedule import analyze_zstd

original = analyze_zstd(program).schedule
print(original.answer, original.reason)
alternative = analyze_for_alternative(original)
if alternative is not None:
    print(alternative.change, len(alternative.item))
    print("Rebuild leaf", alternative.schedule.program != original.program)
```

The result retains a reference to the decoded bytes. The search needs
no witness examples and runs only when explicitly requested. For a
possible or proven conflict involving matches it first tries two encodings
of the **same leaf**. `min6` sets stock Zstd’s `minMatch` to 6, which
can avoid a short copy that keeps an entire page live. The 16 KiB search
window stays the same. `local` restricts copies to their own 2 KiB page.

For zero-argument routines the search can also split pairs of batched
calls to remove a late terminator read, or group independent bodies by
last call position and update their IDs.

Each returned item is shorter than its decoded program and decodes
with the proposed tape. The candidate has its own **yes** for all
successful execution paths. A return value of `None` means the search
found no candidate among these options. It adds no evidence against
the original or other layouts.

Treat a changed program as a new design before funding. Check what
it authorizes, rebuild the commitment and review signatures, including
`CODEPOSITION`. A shared tape gives no proof of policy equivalence.
Check expansion, work and relay for the actual transaction even when
the leaf is unchanged.

### Check a source file and choose a repack

Use Node.js 20+, Python 3.14 with `compression.zstd` and a C compiler.
Run these commands from the repository root. Set `PYTHON` if the
interpreter is installed under a name other than `python3.14`.

```sh
node demo/schedule.mjs check program.reg --explain
node demo/schedule.mjs suggest program.reg
```

Both commands leave the source alone. The first runs the stock schedule
check. At a possible overflow, `--explain` lists the earlier pages,
representative reads with source lines, and the last Zstd destination
pages that need them. The static analysis may combine different paths.
A work-limit fallback can report a page without a source location.
The second command separately searches for alternatives. Add
`--explain` to see where a small routine spans two live pages and
how many bytes it would need to move to fit on one. These offsets
are hints only. Other reads may still need those pages, and shifting
code may change the Zstd matches. Reassemble and check each trial.

Choose a reported method explicitly. For example, if the last byte of a
`BATCH` keeps a page live after returning from its second call, try
`split`. To group independent routine bodies, choose `group`.

```sh
node demo/schedule.mjs repack program.reg trial.reg --using split
node demo/schedule.mjs check trial.reg
```

Repacking writes new, canonical assembly. It can change labels and
discards comments and source-only `ASSERT!` checks. Reapply any
layout checks you need on the new leaf. The tool reassembles the
output and checks every byte against the chosen layout before
creating the file. It refuses to overwrite an existing file.
Normal assembly and disassembly never call the optimizer. Review the
new leaf before funding it.

If `min6` or `local` is offered, keep the original assembly and write
the binary program item, including its selector and tape. For example,
`node demo/schedule.mjs encode program.reg trial.bin --using min6`
writes the checked Zstd alternative.

### Laying out a large program

Through 128 KiB the entire decoded program fits. Above that, picture
the arrival of page 64. Which of pages 0 through 63 can you drop?
If each is still needed by a match or by at least one spending path,
there is no shared tape. Different paths can need different pages.
Apply the same test at every later arrival.

**A simple target is 55 routine pages.** Count distinct 2 KiB pages
touched by the union of callable bodies, including nested calls. Count
aliases once and include both ends of an unaligned body. Group hot
routines together. A program with many tiny routines scattered over
64 pages can fare worse than one page-aligned 110 KiB body.

With no `SLICE … PROGRAM`, main proceeds forward between routine
calls. An `IF` skips ahead. A `REPEAT` can rewind across one page
boundary because its body spans at most 255 bytes. `SIZE … PROGRAM`
uses the decoded length and reads no additional page. Even if detailed
analysis runs out of work budget, the analyzer can rescan these programs
once, pin the called pages and keep the extra page for crossing loops.

The decoder can need eight recent pages for matches. The preceding
page for a loop is already among them. That gives **55 pinned + 8
recent + 1 incoming = 64**. With 60 pinned pages, only three slots
remain for other old pages. Try the actual match plan before moving
code. The [boundary tests](test_page_schedule.py) spend a program
with 60 routine pages and three other match sources. A fourth source
blocks that encoding. Encoding the same program with
[independent pages](basic_zstd.py) makes the spend fit again. Check
the resulting size and relay policy separately.

**Forward slices can also fit.** Keep the loop, return sites and
other code needed during the sweep on pinned pages. Consume slices
in increasing order and skip past the scanned data afterwards.
Jumping ahead for a slice and resuming on an old unpinned page can
extend its lifetime. The [sweep test](test_page_schedule.py) reads
256 consecutive 512-byte slices into a hash chain. Only page zero
needs to stay live for execution. Reading one byte from each earlier
page afterwards exhausts all 64 slots.

The example starts with 32 zero bytes and computes
`state = SHA256(state || chunk)` each time. Choose this construction
only when the protocol calls for that commitment. [`HASH`](../register-script.md#op-hash)
finalizes each input separately. To hash the concatenation, carry the
state across chunks with [`SHA256STREAM UPDATE`](../register-script-introspection.md#streaming-sha-256)
and apply padding once with `FINALIZE`. The scheduling rule works with
either computation.

[Machine-checked bounds and trace assumptions](../lean/README.md#when-a-shared-tape-is-guaranteed)

## Transaction fields and hashing

The [field and hashing instructions](../register-script-introspection.md)
use the same `0xda` grammar in [`execute_register` and `scan_program`](register_vm.py),
[`verify_register_transaction`](register_validation.py) and the
[page scheduler](program_schedule.py).

In [`register_encoding.py`](register_encoding.py), use
`sha256stream(dst, state, *segments)` for UPDATE and pass `width=n`
for FINALIZE to the first 1–32 digest bytes. The literal `IV_SELECTOR`
starts a new hash. Other sources must supply a serialized context.
`hash_segments(dst, n, *segments)` encodes raw FINALIZE from the IV.
Each call accepts up to 64 expanded fields without an additional aggregate byte limit.

Native words in the `0xda` leaf are eight-byte little-endian integers.
`REDUCE` writes its requested width in the same order. The FIPS verifier
uses `BYTEREV` before `DIGITS` to read the checksum nibbles in FIPS order.

Pass `framed=True` to `sha256stream` or `join_segments` to prefix each
field with its eight-byte little-endian byte length, including empty fields
and each entry in a grouped pop. The prefixes count toward the 520-byte
JOIN result limit and the SHA-256 compression charge.

The encoders `chain(dst, state, start, end, widths, *segments)` and
`path(dst, prefix, index, mode, widths, node)` choose the shortest wire
form. Pass the prefix selectors directly to `chain`. It derives the
segment count. Use `CHAIN_WITNESS` as the state to read exactly one
digest-width witness value, even if no rounds remain. Pass
`chain_byte(register)` as the starting index to use one byte of that
register at the innermost loop ordinal. These selectors are specific
to those two operand positions.

The transaction entry point authenticates each RegScript input before
execution, including the decoded program for a compressed witness. Both
`LOADPATH` and `TXGET INPUT_LEAFHASH` use that selection. For an input
validated separately, pass `other_inputs` keyed by input index with
[`TxInput` records](register_auth.py). The host supplies only previously
authenticated paths. Omit the leaf hash for key-path spends.

For output reads and `TX_FEE` the host supplies `SighashContext.outputs` as a tuple
of `(amount, scriptPubKey)` pairs from the transaction used for sighash.
The [single-input fixture](fips205_spend.py) populates this field.

Use `txget(0, TxField.SPENDING_TOTAL)` for the sum of all spent
amounts and `txget(1, TxField.TX_FEE)` for that total less all new
output amounts. Both return eight-byte little-endian words in satoshis
and take no index. Supply `TxInput.amount` for every input, including
those validated separately. [`verify_register_transaction`](register_validation.py)
shares a [`TxFields` cache](register_auth.py) across the transaction's
inputs. Each total is computed on its first use. Missing host data,
overflow and a negative fee raise `RuntimeError`. An out-of-range
index or an ineligible path raises `ScriptFailure`.

Run the [transaction and hashing examples](test_register_extensions.py) with
`python3 -B -m unittest discover -s demo -p test_register_extensions.py`.

The [FIPS 205 compiler](register_fips205.py) emits the standard
verifier with `deque_verifier(public_key)`. Its WOTS+ loop reads
signature states and indexed digits directly with `CHAIN`. With an
OpenSSL build that supports SLH-DSA-SHA2-128s, run the following
from the repository root to check a fresh signature and a damaged
one on both memory backends.

```sh
make -C interpreter check
```

## Tests and interoperability

```sh
python3 -m unittest discover -s demo
```

Give `verify_register_transaction` the inputs in transaction order and
the remaining block weight after accounting for everything except
the RegScript inputs. For each RegScript input provide the witness
items. For other inputs provide the serialized witness size to preserve
indexing. The host authenticates each raw or compressed program and
charges the greater of that input’s physical weight and its absolute
allowance before execution. Each input can spend only its own ticks. The signed WCT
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
with `BIP340SCHNORRVERIFY`. Each example also signs a transaction whose lock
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

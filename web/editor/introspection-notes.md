# Transaction introspection reference

The vault checks where the spend pays. The counter checks the previous
value and requires the next one. In both examples the spender supplies
transaction fields, and the program checks them against the actual spend.
Here are the byte layouts, hash inputs, and size calculations behind those
checks. [Read the comparison](introspection.md)

## Reconstructing the transaction digest

`SIGHASH r14 DEFAULT` puts the actual transaction digest in `r14`. It
commits to the outputs, the spent outputs, and the executing leaf. The
program computes its own expected digest from the fields in the witness
and the outputs it allows. It hashes them as a BIP 341 message with the
RegScript extension. `VERIFY_EQUAL` checks the actual and expected
digests. When they match, the witness fields and the required outputs
describe the actual transaction.
[BIP 341 signature message](https://bitcoin.org/bip/341/#common-signature-message) ·
[Register Script `SIGHASH`](../../register-script.md#transaction-signatures)

```text
expected = TaggedHash("TapSighash", 00 || SigMsg(DEFAULT, 1)
                       || current_leaf_hash || 00 || ffffffff)
SIGHASH r14 DEFAULT;
VERIFY_EQUAL r14 r13;      # r13 contains expected
```

Each fixture builds the output vector before computing `sha_outputs`.
That hash covers the concatenated serialized outputs in order. Each output
contains an eight-byte little-endian value, a CompactSize script length
and the scriptPubKey. The examples fix version 2, locktime 0, one input
at index zero and no annex. The previous-output hash covers exactly one
outpoint. Their one-input policy lets them deduct a fixed 1,000-sat fee and
prevents two inputs from counting the same successor output.

The vault takes `sha_prevouts` and `sha_scriptpubkeys` directly in the
witness. It only uses those two fields as hashes, so opening their
preimages would add bytes and VM work. The counter with a state leaf also
takes `sha_prevouts` directly. All three vault paths and both counters
recompute the sequence hash over exactly one sequence, which preserves
the input-count check. The caboose computes its outpoint from the parent
transaction because the outpoint authenticates the old state.

## Checking the counter state

The P2MR counter keeps its old value in a sibling leaf that always fails
if executed. Combine that sibling with the executing leaf to check the
spent root. Combine the same executing leaf with a sibling for the next
counter value to compute the new root.

The caboose counter stores its value in a separate output. It hashes the
parent transaction without its witness and uses output index zero to
check the current outpoint. It copies the contract script to the new
output and increments the counter in the adjacent `OP_RETURN` output.
[The state caboose pattern](https://delvingbitcoin.org/t/the-path-to-general-computation-on-bitcoin-with-op-cat/1106)

In either example, change the final byte of the witness stream from `29`
to `2a`. The digest check rejects the claimed state because the spent
output and outpoint are fixed. Both counters stop at 255.
[Run the P2MR counter](../playground.html?example=introspection-matt-counter) ·
[Run the caboose counter](../playground.html?example=introspection-caboose-counter)

## NOINPUT and CTV digests

A vault withdrawal with a fixed payout could compare a precomputed
digest directly if `SIGHASH` omitted the funding outpoint, spent script
and executing leaf. Both sketches below use the playground withdrawal.
It pays 98,000 sats to the trigger's chosen key, with transaction version
2, locktime 0 and input sequence 6. The mnemonics for the new modes are
hypothetical extensions to the
[draft instruction set](../../register-script.md#transaction-signatures).

| Committed field | `DEFAULT` | `ALL` with APO | `ALL` with APOAS | CTV |
| --- | --- | --- | --- | --- |
| Version, locktime, all output amounts and scripts | Yes | Yes | Yes | Yes |
| Spent outpoints | All | — | — | — |
| Spent amounts and scriptPubKeys | All | Current input | — | — |
| Input sequences | All | Current input | Current input | All |
| Explicit input and output counts | — | — | — | Yes |
| Current input index | Yes | — | — | Yes |
| Spending transaction's scriptSigs | — | — | — | Hash if any are nonempty |
| Executing leaf | Yes | Yes | — | — |
| Annex and code separator position | Yes | Yes | Yes | — |

Here APO and APOAS mean BIP 118's `ANYPREVOUT` and
`ANYPREVOUTANYSCRIPT`. Register Script uses position `0xffffffff` unless
`SIGHASH` specifies `|CODEPOSITION`, which selects that instruction's
decoded byte offset. `DEFAULT` binds the full input and output vectors, whose
serializations also determine their counts.
[BIP 341](https://bitcoin.org/bip/341/#common-signature-message) ·
[BIP 118](https://bitcoin.org/bip/118/#signature-message) ·
[BIP 119](https://bitcoin.org/bip/119/#detailed-specification)

### NOINPUT via ANYPREVOUTANYSCRIPT

The earlier NOINPUT proposal kept the spent amount and omitted the
spending script. In BIP 118, an APO-style comparison could drop the
outpoint from the witness opening while authenticating the spent amount
and scriptPubKey. APO still commits to the leaf, so
embedding its expected digest in that leaf would create a hash cycle.
An APOAS-style comparison can embed the digest because APOAS also omits
the amount, scriptPubKey and leaf. This example uses BIP 118's exact
`0xc1` digest, with key version `0x01`, no annex and position `0xffffffff`.
[BIP 118 signature message and revisions](https://bitcoin.org/bip/118/#signature-message)

```text
TIMELOCK REL_BLOCKS b6;
SIGHASH r0 ALL|ANYPREVOUTANYSCRIPT;
VERIFY_EQUAL r0 0x157ed9357fc2ee6885837b6789565ae801a73ba8c73d3e7ca92b5e576c1d3c7a;
```

The same template could satisfy that check at any input position with
the matching sequence. Two compatible inputs could both check the same
payout and count it twice. Enforcing the original withdrawal's one-input
rule would require a separate check.
[BIP 118 signature replay](https://bitcoin.org/bip/118/#signature-replay) ·
[BIP 119 on input count](https://bitcoin.org/bip/119/#committing-to-the-number-of-inputs)

### CTV as a digest

`SIGHASH CTV` could return the raw BIP 119 template hash, so an existing
CTV commitment would also work as the comparison literal. This sketch
uses BIP 119's single SHA256 and serialization, with no TapSighash tag or
leaf extension. For this fixture, the scriptSig hash is absent, the
input and output counts are both one, and the current input index is zero.
[BIP 119 template hash](https://bitcoin.org/bip/119/#detailed-specification)

```text
TIMELOCK REL_BLOCKS b6;
SIGHASH r0 CTV;
VERIFY_EQUAL r0 0x3caba7c0d29b99f2d4a5e2288b41fe3beb8dbf928c7086de6a0cb154a84d8ca6;
```

```text
SHA256(LE32(2) || LE32(0) || LE32(1) || SHA256(LE32(6))
       || LE32(1) || SHA256(serialized payout) || LE32(0))
```

The CTV comparison pins the single input and its index. It fixes the
payout amount while leaving the spent amount, and therefore the fee for
this one-input transaction, dependent on the funding output. The trigger
can still use `DEFAULT` to authenticate the funding fields and enforce
the value of the pending output. The caboose counter still needs an
outpoint commitment to authenticate the parent transaction's state.

With the existing two-byte `SIGHASH` encoding, either sketch would use a
40-byte flat withdrawal program and 37 other witness bytes for the empty stream,
depth-one control block and framing, for 77 bytes combined. The current
withdrawal fixture uses 106 program bytes and 141 other witness bytes,
for 247 bytes combined. In the CTV sketch, committing
to version 2 and sequence 6 already gives the six-block delay under
BIP 68. The explicit `TIMELOCK` keeps the policy visible in the script.
[BIP 68](https://bitcoin.org/bip/68/) ·
[Run the current withdrawal](../playground.html?example=introspection-vault-withdraw)

### Sizing the trigger and recovery

The redesigned triggers keep the `DEFAULT` checks, hot-key signature
and recovery sibling from the earlier flat fixture. They replace its 205-byte block
that constructs the withdrawal leaf. The new block starts with the pending
value in `r6` and the fee in `r7`. It subtracts the second fee, requires
a positive payout and hashes the serialized payout chosen by the hot key.
[Current trigger source](../wasm/introspection_samples.py)

```text
READ r10 32;
LT r11 r7 r6;
VERIFY r11;
SUB r8 r6 r7;
CONST r9 0x225120;
HASH r8 32 r8 r9 r10;
```

The trigger uses that output hash to calculate the CTV or APOAS digest
above. It hashes the encoded leaf prefix and the digest together under
`TapLeaf`, then checks the pending output with the existing remainder of
the trigger. The historical estimates of 127 bytes for CTV and 155 for
APOAS include two byte reversals that the native little-endian amounts
now let us omit. The trigger commits to the proposed
two-byte `SIGHASH` instruction as data.

The recovery leaf computes the cold payout from the actual spent amount.
The earlier flat fixture used 148 other witness bytes, including the
input data and control path. The current fixture uses 141. With a
fixed funded amount, a separate recovery design
could use just `SIGHASH CTV` and `VERIFY_EQUAL`, for a 37-byte program
and 37 other witness bytes at depth one. The original vault and pending
output require different exact payout templates because the trigger
deducts a fee. A fixed payout also leaves any excess funded value to
the transaction fee in this one-input, one-output design.

### Sizing the P2MR path operations

These estimates use the original single-sibling accessor. The
[`LOADPATH` instruction](../../register-script-introspection.md#loadpath)
replaces the contents of a `u256` region of at least 128 slots with
the whole path and uses a dynamic fold count. In the playground,
`LOADPATH m0 b0;` takes three bytes and
`PATH TAPBRANCH r7 r7 m0 b1;` takes five. These sizes exclude the
bank declaration and any depth check.

In the earlier flat CTV sketch, a 35-byte `CONST` supplies the recovery
leaf hash. A 94-byte block sorts the replacement and recovery hashes
using `SLICE` and `LT`, then hashes them with the `TapBranch`
tag. Addressed `PATH` adds height and parent-index fields and orders siblings by
index. A P2MR branch hashes only the two children sorted by byte value.
[Trigger assembly](../wasm/introspection_samples.py) ·
[RegScript `PATH`](../../register-script.md#addressed-hashing) ·
[BIP 360](https://bitcoin.org/bip/360/#script-validation)

For sizing, assume a two-byte opcode header and two one-byte operands
for each of these proposed instructions:

```text
# r7 holds the replacement TapLeaf hash.
GETP2MRPATH r8 b0 b1;     # Sibling zero, require path depth one.
TAPBRANCH r7 r7 r8;       # Tagged hash of the lexicographically sorted children.
```

`GETP2MRPATH` reads the authenticated control block, so the 246 other
witness bytes stay the same for this fixture. Replacing the literal with
the four-byte accessor saves 31 program bytes. Replacing the 94-byte
scripted branch hash with the four-byte `TAPBRANCH` saves 90 more. In
these estimates the 77-byte withdrawal stays the same, and the shortened
trigger stays above the CompactSize threshold of 253 bytes. These are
byte estimates for hypothetical encodings.

The expected-depth check makes the single fold cover the full path.
For deeper trees, read one authenticated sibling per level and fold
leaf to root. A full 128-level path is 4,096 bytes, so returning it as
one register value would exceed the 520-byte limit. This variant carries
the sibling from the funded tree forward. A deployment that requires the
same cold leaf across different trees would also compare the fetched
hash with the expected recovery hash. [RegScript value limits](../../register-script.md#entry-and-exit)

### Sizing relative replacement

`REPLACERELATIVEATDEPTH` can take a replacement hash and an offset from
the executing leaf. It starts at that offset in the authenticated path
and folds every remaining sibling through `TapBranch`. Offset zero
replaces the executing leaf and preserves every sibling branch.

```text
# r7 holds the replacement TapLeaf hash.
REPLACERELATIVEATDEPTH r7 b0 r7;
```

At four bytes, this replaces the 35-byte sibling literal and the
94-byte scripted branch hash with a single instruction. The trigger
uses 326 program bytes and 246 other witness bytes, or 572 total.
Its 77-byte withdrawal brings the combined path to 649 bytes.

The opcode in this estimate returns a root. The existing trigger still
serializes the expected pending output and checks it via `DEFAULT`.
That step carries the outpoint, amount, length-prefixed spent script
and executing leaf hash in the stream (36 + 8 + 35 + 32 = 111 bytes).
A version that checked an indexed output directly would also need a
value rule. BIP 345 accumulates each input's contribution per output,
which lets it batch inputs without counting the same value twice.
[BIP 345 value accounting](https://bitcoin.org/bip/345/#deferred-check-evaluation)

### Sizing indexed transaction reads

`TXGET dst field [index]` copies a field from a
transaction or spent output into a register. The encoding uses a
two-byte opcode header with the destination, a one-byte field selector,
and a one-byte scalar operand for indexed fields. That makes a global
read three program bytes and an indexed read four. Either read
costs one tick, even for a 520-byte script.

| Scope | Example selectors | Returned bytes |
| --- | --- | --- |
| Transaction | `VERSION`, `LOCKTIME`, `INPUT_COUNT`, `OUTPUT_COUNT` | Four-byte little-endian wire values or counts |
| Transaction totals | `SPENDING_TOTAL`, `TX_FEE` | Eight-byte little-endian sum of all input amounts or fee in satoshis |
| Current input | `INPUT_INDEX`, `HAS_ANNEX` | Four-byte little-endian index or one byte `00`/`01` |
| Indexed input | `INPUT_PREVOUT`, `INPUT_SEQUENCE`, `INPUT_AMOUNT`, `INPUT_SCRIPT` | Wire outpoint, four-byte sequence, eight-byte amount, or raw spent scriptPubKey |
| Indexed output | `OUTPUT_AMOUNT`, `OUTPUT_SCRIPT` | Eight-byte little-endian amount or raw scriptPubKey |

The [selected leaf hash](../../register-script-introspection.md#authenticated-script-paths)
is available as `INPUT_LEAFHASH`. The estimates here use the selectors
above.

Indexed reads take a nonnegative word and fail if it is out of
bounds. Bitcoin's eight-byte little-endian amounts can pass directly
from `TXGET` to arithmetic and back into an output preimage. A
script read returns the script bytes without a length prefix and fails
if they exceed the VM's 520-byte limit. `INPUT_AMOUNT` and `INPUT_SCRIPT`
read the previous output selected by that input.
[Field rules and executable model](../../register-script-introspection.md#indexed-transaction-fields) ·
[RegScript value limits](../../register-script.md#entry-and-exit) ·
[BIP 341 spent-output fields](https://bitcoin.org/bip/341/#common-signature-message)

The trigger and recovery estimates preserve the current version, locktime,
single input, single output, sequence and annex rules. The input-count
check makes the current input index zero. Both leaves use these guards:

```text
TXGET r0 VERSION;
VERIFY_EQUAL r0 0x02000000;
TXGET r0 LOCKTIME;
VERIFY_EQUAL r0 z4;
TXGET r0 INPUT_COUNT;
VERIFY_EQUAL r0 0x01000000;
TXGET r0 OUTPUT_COUNT;
VERIFY_EQUAL r0 0x01000000;
TXGET r0 INPUT_SEQUENCE b0;
VERIFY_EQUAL r0 0xfdffffff;
TXGET r0 HAS_ANNEX;
VERIFY_EQUAL r0 b0;
```

#### Current encoding with direct reads

Using the [playground programs](../wasm/introspection_samples.py) and
the `TXGET` encoding, the six guards take 47 bytes. The withdrawal
checks sequence 6 instead of `0xfffffffd`. Each program uses one directory
byte, the guards, four bytes for `INPUT_AMOUNT` and 16 for the existing
fee calculation. These estimates count raw bytes and assume no new digest
or tree operations.

| Spend | Estimated program bytes | Other witness bytes | Total bytes |
| --- | ---: | ---: | ---: |
| Vault trigger | 319 | 135 | 454 |
| Delayed withdrawal | 116 | 37 | 153 |
| Vault recovery | 114 | 37 | 151 |

Recovery adds two indexed reads and two `VERIFY_EQUAL` instructions
to compare the 34-byte script literal and the amount, for 46 more
bytes. The withdrawal adds a two-byte relative timelock. The trigger
uses 102 bytes to construct the revised withdrawal leaf, 83 to load
the recovery hash and compute the branch, 20 to build and check the
output and 46 to verify the hot-key signature.

#### Earlier flat CTV sketch

In the earlier encoding the guards took 51 bytes. The four-byte
`INPUT_AMOUNT` read supplies the same value to the existing fee
arithmetic. The trigger builds its CTV withdrawal leaf and uses
`GETP2MRPATH` and `TAPBRANCH` to compute the
pending root. It prefixes that root with `5220` to make the expected
scriptPubKey. Recovery uses its fixed cold scriptPubKey. Each compares
the actual script and amount of output zero directly. With several
inputs, a value-preservation policy would need to assign distinct
outputs or account for the sum allocated to a shared output, as
`OP_VAULT` does. [BIP 345 value accounting](https://bitcoin.org/bip/345/#deferred-check-evaluation)

The trigger still reads the 32-byte payout key and 64-byte hot-key
signature. `SIGHASH DEFAULT` supplies the message for that signature
check. Its 290-byte program and 135 other witness bytes total 425 bytes.
Recovery's 132-byte program reads all transaction data from the host,
so its empty stream, control block and framing cost 37 bytes. Together
they total 169 bytes. The CTV withdrawal stays at 77 bytes for a
502-byte trigger-and-withdraw path. These figures assume the proposed
encodings.

## Script size and cost

**RegScript fixtures.** The total adds the revealed program to the other
witness bytes, which cover the stream, control block and CompactSize framing.
The signed rows use the RegScript leaf. Hypothetical rows retain
the flat bytecode used in the original sizing experiment.
The transaction size also counts the base inputs and outputs and the
two-byte SegWit marker and flag. The playground reports dispatched
instructions and ticks spent, including one tick per eight decoded
program bytes, rounded up. Transaction weight measures block space.
[RegScript work accounting](../../register-script.md#work-accounting) ·
[BIP 141 transaction weight](https://bips.dev/141/#transaction-size-calculations)

| Spend | Program + other witness = total bytes | Transaction weight / vB | Instructions executed | VM ticks spent |
| --- | ---: | ---: | ---: | ---: |
| Vault trigger | 294 + 239 = 533 | 911 / 228 | 44 | 383 |
| Trigger constructing CTV withdrawal | 451 + 246 = 697 | 1,075 / 269 | — | — |
| Trigger constructing APOAS withdrawal | 479 + 246 = 725 | 1,103 / 276 | — | — |
| CTV trigger with indexed transaction reads (sketch) | 290 + 135 = 425 | 803 / 201 | — | — |
| Delayed withdrawal | 106 + 141 = 247 | 625 / 157 | 20 | 97 |
| Delayed withdrawal with CTV digest (sketch) | 40 + 37 = 77 | 455 / 114 | — | — |
| Delayed withdrawal with APOAS (sketch, before input-count check) | 40 + 37 = 77 | 455 / 114 | — | — |
| Vault recovery | 109 + 141 = 250 | 628 / 157 | 20 | 98 |
| Vault recovery with indexed transaction reads (sketch) | 132 + 37 = 169 | 547 / 137 | — | — |
| Counter with P2MR state leaf | 177 + 110 = 287 | 665 / 167 | 66 | 209 |
| Counter with `OP_RETURN` caboose | 136 + 149 = 285 | 711 / 178 | 31 | 149 |

The caboose reuses the contract script and checks one parent TXID.
Its raw witness costs two fewer bytes than the P2MR state leaf, which
calls the same routine to reconstruct two sorted Merkle roots.
Adding the 12-byte `OP_RETURN` output costs another 48 weight units,
so the caboose costs 46 more weight units for this transition.

### Compact Zstd presentation

The [compact encoder](../../demo/p2mr_transport.py) produces the following
program items, including the encoding tag and length. Each shorter item
decodes to the original committed bytes and funds the same execution.
The withdrawal, recovery and state leaf counter keep their raw programs.

| Spend | Raw program | Selected program item | Selected witness |
| --- | ---: | ---: | ---: |
| Vault trigger | 294 | 252 | 489 |
| Delayed withdrawal | 106 | 106 | 247 |
| Vault recovery | 109 | 109 | 250 |
| Counter with P2MR state leaf | 177 | 177 | 287 |
| Counter with `OP_RETURN` caboose | 136 | 127 | 276 |

The trigger’s 252-byte item takes a one-byte CompactSize prefix in place
of three bytes. The trigger and withdrawal together take 736 witness
bytes. The selected caboose witness saves 11 bytes over the state leaf.
Its extra output brings the net cost to 37 more weight units.

### OP_VAULT and CTV

| Published depth-one spend | Program + other witness = total bytes | Encoded instructions |
| --- | ---: | ---: |
| `OP_VAULT` trigger | 41 + 170 = 211 | 6 |
| Timelocked CTV withdrawal | 37 + 68 = 105 | 5 |
| `OP_VAULT_RECOVER` | 34 + 69 = 103 | 2 |

The CTV sketch saves 32 bytes in the depth-one P2MR control block and
spends four of those bytes on a three-byte longer program and the empty
stream's length prefix. That saves 28 bytes overall relative to the
Tapscript withdrawal.

The totals include the published witnesses’ item counts and length
prefixes. Both triggers check one Schnorr signature. The 294-byte
RegScript trigger embeds 74 bytes of the withdrawal program to build
the next leaf at spend time. `OP_VAULT` handles this inside the opcode,
along with checking the updated Taproot key and accounting for value.

The BIP 345 trigger and recovery preserve the vault input value. Any fee
inputs or anchors add weight beyond these figures. BIP 345 also supports
partial withdrawals, revaulting, and batching. In the RegScript example,
the program moves the full amount minus a fixed fee.
[BIP 345](https://bitcoin.org/bip/345/) ·
[Published OP_VAULT test transactions](https://gist.github.com/jamesob/ad7e9b7096388eb0c8bfd34715bb87e9)

### Pricing the OP_VAULT tree update

Taproot authentication already folds the control block into the root of
the coin being spent. `OP_VAULT` starts with the replacement leaf hash
and folds the same siblings again to check the new output. A different
replacement leaf generally gives different intermediate nodes along the
path. The validator also checks the new Taproot tweak.
[BIP 341 script validation](https://bitcoin.org/bip/341/#script-validation-rules) ·
[BIP 345 trigger evaluation](https://bitcoin.org/bip/345/#op_vault-evaluation)

| Taproot path depth | 1 | 128 |
| --- | ---: | ---: |
| Sibling bytes in the control block | 32 | 4,096 |
| Extra `TapBranch` hashes for the replacement | 1 | 128 |
| Extra SHA256 compression blocks with a cached tag midstate | 2 | 256 |
| BIP 345 charge per `OP_VAULT` evaluation | 60 | 60 |

The compression block count covers the branch fold. Each `TapBranch`
hash appends two 32-byte child hashes to a tagged SHA256 midstate.
Those 64 bytes fill one block and padding fills another. The count
excludes hashing the replacement leaf and checking the output key.
[BIP 341 tagged hashes](https://bitcoin.org/bip/341/#specification)

BIP 342 gives an input 50 budget units plus one for each serialized
witness byte, including the control block. A deeper path therefore
pays more block weight and funds a larger budget. Each `OP_VAULT`
evaluation still spends 60 units, regardless of the work added by
recomputing the path. BIP 345 cites a worst-case cost of about two
Schnorr verifications, which would debit 100 units under BIP 342, and
settles on 60 based on potential midstate caching. That makes a case
for charging the fold by depth or calibrating a flat charge against
the optimized worst case. RegScript's hash prices account for SHA256
blocks separately from signature checks, so its work units use a
different scale from the Tapscript sigops budget.
[BIP 342 resource limits](https://bitcoin.org/bip/342/#resource-limits) ·
[BIP 345 rationale](https://bitcoin.org/bip/345/#rationale) ·
[RegScript work accounting](../../register-script.md#work-accounting)

### Compact CCV counter

A BIP 443 counter can put one leaf under the special NUMS key and use
`CCV` twice. The first call verifies the witness's old ScriptNum against
the current input. The second binds the increment to output zero with
the same taptree and preserves the input value. For the step from 41 to
42 the argument is one byte, the script is 20 bytes and the depth-zero
Taproot control block is 33 bytes. With four bytes of framing, the
20-byte program and 38 other witness bytes total 58 bytes. Any fee
funding for the script below comes from a separate input.
[BIP 443 input and output checks](https://bitcoin.org/bip/443/#examples)

```text
OP_DUP OP_1NEGATE OP_0 OP_1NEGATE OP_1NEGATE OP_CHECKCONTRACTVERIFY
OP_DUP OP_0 <ff00> OP_WITHIN OP_VERIFY
OP_1ADD
OP_0 OP_0 OP_1NEGATE OP_0 OP_CHECKCONTRACTVERIFY
OP_1
```

`<ff00>` is a two-byte ScriptNum push for 255. The leaf contains 18
encoded instructions. For the two nonempty states, CCV applies a data
tweak and a Taproot tweak in each call. The RegScript counter spends
more witness bytes and hashes both commitments in the VM. The BIP 443
draft leaves its sigops budget unspecified.
[BIP 443 opcode and tweak semantics](https://bitcoin.org/bip/443/#specification)

### Published OP_CAT caboose

The Wildlife Sanctuary signet increment has a 446-byte program and 239
other witness bytes, for 685 bytes combined in a 309 vB transaction.
Its tapscript encodes 265 instructions, including 53 `OP_CAT` instructions and one
`OP_CHECKSIGVERIFY`. Those counts include pushes and both branches of
conditionals. The Schnorr check binds the reconstructed transaction
digest. The state uses a 43-byte P2WSH output with 330 sats and room for
a four-byte counter and four-byte randomizer in its committed script.
The 178 vB RegScript example puts a one-byte counter in a zero-value
output and checks the digest directly with `SIGHASH DEFAULT`.
[Raw transaction and state format](https://github.com/Bitcoin-Wildlife-Sanctuary/covenants-examples/blob/main/src/counter/SIGNET.md#step-6-assemble-the-state-update-transaction-using-test_consistency)

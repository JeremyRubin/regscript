# Transaction introspection in Register Script

Transaction introspection lets a script check the transaction spending
its coin. A vault can require an intermediate output with a recovery
path. A stateful contract can require the next output to carry its program
and updated state. These examples run in the playground using the draft
Register Script leaf.

## Check the spending transaction

`SIGHASH r14 DEFAULT` returns the digest of the spending transaction,
including all outputs, the spent outputs and the executing leaf. The
program reads the fields it needs from the witness, constructs the
outputs its policy allows, and hashes the resulting BIP 341 message
with the Register Script extension. `VERIFY_EQUAL` checks that this
digest matches the host's digest. This authenticates the fields the
program was given and enforces the outputs it constructed.
[BIP 341 signature message](https://bitcoin.org/bip/341/#common-signature-message) ·
[Register Script `SIGHASH`](../../register-script.md#transaction-signatures)

```text
expected = TaggedHash("TapSighash", 00 || SigMsg(DEFAULT, 1)
                       || current_leaf_hash || 00 || ffffffff)
SIGHASH r14 DEFAULT
VERIFY_EQUAL r14 r13      # r13 contains expected
```

Each fixture builds the output vector before computing `sha_outputs`.
That hash covers the concatenated serialized outputs in order. Each output
contains an eight-byte little-endian value, a CompactSize script length
and the scriptPubKey. The examples fix version 2, locktime 0, one input
at index zero and no annex. The previous-output hash covers exactly one
outpoint. Their one-input policy lets them deduct a fixed 1,000-sat fee and
prevents two inputs from counting the same successor output.

## Vault with delayed withdrawal and recovery

1. **Trigger.** The hot key signs a spend from the vault. The witness
   supplies the payout key, and the program inserts it into a withdrawal
   leaf template. It hashes that leaf with the existing recovery leaf and
   requires the resulting P2MR output. [Run the trigger](../playground.html?example=introspection-vault-trigger)
2. **Withdraw.** The withdrawal leaf requires a six-block relative lock
   and directs the pending funds to the payout chosen at trigger time.
   The playground checks the input sequence. Block validation enforces
   the age of the pending output. [Run the withdrawal](../playground.html?example=introspection-vault-withdraw)
3. **Recover.** The same recovery leaf is available from the vault and
   the pending output. Anyone can use it to move the funds to the fixed
   cold destination. [Run recovery from the pending output](../playground.html?example=introspection-vault-recover)

**OP_VAULT comparison.** BIP 345's trigger replaces the active tapleaf and
preserves its sibling paths. The usual construction places a relative lock
and a withdrawal template hash in the replacement leaf. This RegScript
example rebuilds the two-leaf P2MR root using ordinary hash instructions
and commits to one payout script. The BIP also describes partial withdrawals,
revaulting and batching. The fixture moves the entire balance minus its
fixed fee at each step. [BIP 345](https://bitcoin.org/bip/345/)

## MATT-style counter with state in the commitment

The spent P2MR root commits to two leaves. One runs the counter program.
The other commits to the byte `29` (41) and always fails if executed. The
program reconstructs the spent root from the witness's claimed counter and
the executing leaf hash. It adds one, then requires the successor output to
keep the same program leaf and commit to `2a` (42) in the state leaf. The
digest comparison authenticates both roots. [Run the counter](../playground.html?example=introspection-matt-counter)

**MATT comparison.** `OP_CHECKCONTRACTVERIFY` (CCV) opens old state and
checks new state via tweaks to P2TR keys. It also has transaction-wide
amount rules that can aggregate multiple inputs into one successor output.
This example puts the state commitment in a P2MR sibling hash, requires an
exact successor value after the fee and uses hashes to authenticate both roots. It
illustrates a state transition from MATT (Merkleize All The Things).
[MATT](https://merkle.fun/) · [BIP 443](https://bitcoin.org/bip/443/)

## Caboose counter with state in a second output

Output zero holds the funds and the contract script. Output one is a
zero-value `OP_RETURN` containing the counter. The script in output zero
stays byte-for-byte identical as the counter changes.

The witness supplies the parent transaction's input outpoint and counter.
The program rebuilds the parent's stripped serialization from its fixed
shape, the spent output's data and the claimed counter. `HASH256` gives
the wire-order parent TXID. The program appends output index zero and
uses the resulting outpoint in its reconstruction of the spending digest.
This binds the old state to the actual parent. It requires the spending
transaction to recreate output zero and write the incremented counter into
output one. [Run the caboose](../playground.html?example=introspection-caboose-counter)

**OP_CAT caboose comparison.** The original technique authenticates
transaction data through a Schnorr signature trick with `OP_CAT`. Here the
script compares directly with `SIGHASH DEFAULT` and uses `HASH256` to bind
the parent. The separate output makes state public and gives the contract
a stable scriptPubKey. The MATT-style example above places the state in
the output commitment and uses one output per transition.
[The state caboose pattern](https://delvingbitcoin.org/t/the-path-to-general-computation-on-bitcoin-with-op-cat/1106)

In either counter example, open **Witness stream**, change its final byte
from `29` to `2a`, and run the script. The outpoint and spent output stay
fixed, so the digest check rejects the claim. Both counters stop at 255.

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
| Annex and signature site | Yes | Yes | Yes | — |

Here APO and APOAS mean BIP 118's `ANYPREVOUT` and
`ANYPREVOUTANYSCRIPT`, using its code separator position as the signature
site. `DEFAULT` binds the full input and output vectors, whose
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
`0xc1` digest, with key version `0x01`, no annex and site `0xffffffff`.
[BIP 118 signature message and revisions](https://bitcoin.org/bip/118/#signature-message)

```text
TIMELOCK REL_BLOCKS b6
SIGHASH r0 ALL|ANYPREVOUTANYSCRIPT
VERIFY_EQUAL r0 0x157ed9357fc2ee6885837b6789565ae801a73ba8c73d3e7ca92b5e576c1d3c7a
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
TIMELOCK REL_BLOCKS b6
SIGHASH r0 CTV
VERIFY_EQUAL r0 0x3caba7c0d29b99f2d4a5e2288b41fe3beb8dbf928c7086de6a0cb154a84d8ca6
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
40-byte withdrawal program and a 77-byte input witness with its empty
stream and depth-one control block. The current withdrawal fixture uses
181 program bytes and a 329-byte witness. In the CTV sketch, committing
to version 2 and sequence 6 already gives the six-block delay under
BIP 68. The explicit `TIMELOCK` keeps the policy visible in the script.
[BIP 68](https://bitcoin.org/bip/68/) ·
[Run the current withdrawal](../playground.html?example=introspection-vault-withdraw)

## Script size and cost

**RegScript fixtures.** Program bytes are the revealed leaf. Witness
bytes include the stream, leaf, control block and CompactSize framing.
The transaction size also counts the base inputs and outputs and the
two-byte SegWit marker and flag. Instructions and work units are the
playground's execution counters for these witnesses. Work units measure
the draft VM budget. Transaction weight measures block space and fees.
[RegScript work accounting](../../register-script.md#work-accounting) ·
[BIP 141 transaction weight](https://bips.dev/141/#transaction-size-calculations)

| Spend | Program bytes | Witness bytes | Transaction weight / vB | Instructions executed | VM work units |
| --- | ---: | ---: | ---: | ---: | ---: |
| Vault trigger | 529 | 775 | 1,153 / 289 | 56 | 243 |
| Delayed withdrawal | 181 | 329 | 707 / 177 | 25 | 105 |
| Vault recovery | 178 | 326 | 704 / 176 | 24 | 104 |
| Counter with P2MR state leaf | 490 | 606 | 984 / 246 | 83 | 243 |
| Counter with `OP_RETURN` caboose | 213 | 362 | 788 / 197 | 35 | 150 |

In the RegScript counters, the caboose saves 244 witness bytes by
reusing the contract script and checking one parent TXID. The P2MR
state leaf variant reconstructs two sorted Merkle roots. Adding the
12-byte `OP_RETURN` output costs 48 weight units, so the caboose saves
196 weight units overall for this transition.

### OP_VAULT and CTV

| Published depth-one spend | Script bytes | Witness bytes | Encoded instructions |
| --- | ---: | ---: | ---: |
| `OP_VAULT` trigger | 41 | 211 | 6 |
| Timelocked CTV withdrawal | 37 | 105 | 5 |
| `OP_VAULT_RECOVER` | 34 | 103 | 2 |

These witness sizes include item counts and length prefixes in the
published transactions. The trigger uses one Schnorr check in both
implementations. The 529-byte RegScript trigger also carries 146 bytes
of the withdrawal program as a literal so it can construct the next
leaf at spend time. `OP_VAULT` builds the leaf, verifies the updated
Taproot key and accounts for the vault value inside the opcode. The
BIP 345 trigger and recovery preserve the vault input value, so their
fee inputs or anchors can add weight beyond the witness shown here.
[BIP 345](https://bitcoin.org/bip/345/) ·
[Published OP_VAULT test transactions](https://gist.github.com/jamesob/ad7e9b7096388eb0c8bfd34715bb87e9)

### Compact CCV counter

A BIP 443 counter can put one leaf under the special NUMS key and use
`CCV` twice. The first call verifies the witness's old ScriptNum against
the current input. The second binds the increment to output zero with
the same taptree and preserves the input value. For the step from 41 to
42 the argument is one byte, the script is 20 bytes and the depth-zero
Taproot control block is 33 bytes. Four bytes of witness framing bring
the total to 58 bytes for the contract input. This estimate uses the
script below, with any fee funding accounted for in a separate input.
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

The Wildlife Sanctuary signet increment has a 446-byte tapscript, a
685-byte input witness and a 309 vB transaction. Its tapscript encodes
265 instructions, including 53 `OP_CAT` instructions and one
`OP_CHECKSIGVERIFY`. Those counts include pushes and both branches of
conditionals. The Schnorr check binds the reconstructed transaction
digest. The state uses a 43-byte P2WSH output with 330 sats and room for
a four-byte counter and four-byte randomizer in its committed script.
The 197 vB RegScript increment uses a one-byte public counter in a
zero-value output and binds the digest directly with `SIGHASH DEFAULT`.
[Raw transaction and state format](https://github.com/Bitcoin-Wildlife-Sanctuary/covenants-examples/blob/main/src/counter/SIGNET.md#step-6-assemble-the-state-update-transaction-using-test_consistency)

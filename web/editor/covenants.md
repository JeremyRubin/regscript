# Covenants in Register Script

A covenant constrains the transaction that spends a coin. A vault can
require an intermediate output with a recovery path. A stateful contract
can require the next output to carry its program and updated state.
These examples run in the playground using the draft Register Script leaf.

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
outpoint. Their one-input policy lets them deduct a fixed 1,000-sat fee
without having two covenant inputs count the same successor output.

This is also the basis for a template check. A fixed payment can hash a
script-committed output vector. BIP 119's `OP_CHECKTEMPLATEVERIFY`
compares a template hash that omits prevout identities and spent amounts,
so the template can be reused across different funding outpoints directly.
Here the program reconstructs those fields for each spend.
[BIP 119](https://bitcoin.org/bip/119/)

## Vault with delayed withdrawal and recovery

1. **Trigger.** The hot key signs a spend from the vault. The witness
   supplies the payout key, and the program inserts it into a withdrawal
   leaf template. It hashes that leaf with the existing recovery leaf and
   requires the resulting P2MR output. [Run the trigger](../playground.html?example=covenant-vault-trigger)
2. **Withdraw.** The withdrawal leaf requires a six-block relative lock
   and directs the pending funds to the payout chosen at trigger time.
   The playground checks the input sequence. Block validation enforces
   the age of the pending output. [Run the withdrawal](../playground.html?example=covenant-vault-withdraw)
3. **Recover.** The same recovery leaf is available from the vault and
   the pending output. Anyone can use it to move the funds to the fixed
   cold destination. [Run recovery from the pending output](../playground.html?example=covenant-vault-recover)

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
digest comparison authenticates both roots. [Run the counter](../playground.html?example=covenant-matt-counter)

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
output one. [Run the caboose](../playground.html?example=covenant-caboose-counter)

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

# Lightning spending paths

A Lightning payment can settle when the receiver reveals a secret. If
the secret never arrives, the sender can recover the funds after a
timeout. And if a party broadcasts a revoked commitment, the other
party can claim the output with the revocation key.

These examples implement those three ways to spend an offered HTLC
(hash time-locked contract) as three leaves of a P2MR tree. Each spend
reveals its chosen program and Merkle path. You can replay the transactions
with the public test keys and inspect the BIP 340 signatures that bind
the input and destination through [`SIGHASH DEFAULT`](../../register-script.md#op-sighash).
[BOLT 3 offered HTLC](https://github.com/lightning/bolts/blob/master/03-transactions.md#offered-htlc-outputs)

| Spend | Checks | Witness |
| --- | --- | ---: |
| Payment preimage | The 32-byte preimage matches the payment hash, and the receiver signs. | 257 B |
| HTLC timeout | [`TIMELOCK ABS_HEIGHT`](../../register-script.md#timelocks) checks lock time 900,000. Both HTLC keys sign the timeout transaction. | 270 B |
| HTLC revocation | The revocation key signs a claim of the commitment output. | 184 B |
| Delayed sweep | `TIMELOCK REL_BLOCKS` checks the sender's 144-block delay. The sender's delayed key signs. | 160 B |
| Timeout revocation | The revocation key signs a claim of the timeout output, with no relative delay. | 152 B |

The timeout transaction pays to a second P2MR tree with two leaves. The
delayed sweep and timeout revocation spend output zero of that exact
transaction. The timeout signatures commit to the delayed output, and
the two recovery paths spend the same outpoint. The playground checks
the program, path, and transaction fields. On chain, the host applies
transaction finality and counts the relative delay from confirmation of
the spent output. [BOLT 3 second-stage transactions](https://github.com/lightning/bolts/blob/master/03-transactions.md#htlc-timeout-and-htlc-success-transactions) ·
[Register Script timelocks](../../register-script.md#timelocks)

Start with the payment preimage path. Select **Debug script** and step
through `READ`, `HASH`, and `VERIFY_EQUAL`. Change the first byte in
**Witness stream** to see the hash check fail. In the timeout example,
`SIGHASH` computes one digest that both signature checks reuse.

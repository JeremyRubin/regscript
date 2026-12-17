# Lightning spending paths

A Lightning payment can settle when the receiver reveals a secret. If
the secret never arrives, the sender can recover the funds after a
timeout. And if a party broadcasts a revoked commitment, the other
party can claim the output with the revocation key.

An offered hash time-locked contract (HTLC) gives each of those three
paths its own program in a Pay-to-Merkle-Root (P2MR) tree. The spender
reveals the program it uses and the sibling hashes needed to check it
against the output. The examples include BIP 340 signatures over
`SIGHASH DEFAULT`, the transaction digest that commits to the input and
destination. [`SIGHASH` specification](../../register-script.md#op-sighash) ·
[BOLT 3 offered HTLC](https://github.com/lightning/bolts/blob/master/03-transactions.md#offered-htlc-outputs)

| Spend | Checks | Raw script | Tagged 4HALF script | Raw witness |
| --- | --- | ---: | ---: | ---: |
| Payment preimage | The 32-byte preimage matches the payment hash, and the receiver signs. | 65 B | 91 B | 262 B |
| HTLC timeout | [`TIMELOCK ABS_HEIGHT`](../../register-script.md#timelocks) checks lock time 900,000. Both HTLC keys sign the timeout transaction. | 75 B | 100 B | 304 B |
| HTLC revocation | The revocation key signs a claim of the commitment output. | 52 B | 83 B | 185 B |
| Delayed sweep | `TIMELOCK REL_BLOCKS` checks the sender's 144-block delay. The sender's delayed key signs. | 60 B | 88 B | 161 B |
| Timeout revocation | The revocation key signs a claim of the timeout output immediately. | 52 B | 83 B | 153 B |

The payment leaf commits to the payment hash and receiver key with one
SHA-256 digest. The spender includes the receiver key in the witness.
The timeout leaf commits to the ordered pair of HTLC keys. It reads that
pair from the witness and runs the same signature check once per key.
These commitments save script bytes and add 32 and 64 bytes of witness
arguments, respectively. [Compare script sizes](../size-comparison.html)

The timeout transaction creates a new output with two ways to spend it.
The sender can sweep it after 144 blocks, or the other party can spend
it immediately with the revocation key. Both paths spend output zero
of the signed timeout transaction. The playground checks the program,
Merkle path, and transaction fields. A Bitcoin node would also check
transaction finality and count the delay from when the timeout output
confirmed. [BOLT 3 second-stage transactions](https://github.com/lightning/bolts/blob/master/03-transactions.md#htlc-timeout-and-htlc-success-transactions) ·
[Register Script timelocks](../../register-script.md#timelocks)

Start with the payment secret. Select **Debug script** and step through
the read, hash, and comparison. Change the first byte in **Witness stream**
to see the comparison fail. In the timeout example, both signature checks
use the same digest. [Run payment settlement](../playground.html?example=lightning-htlc-success) ·
[Run the timeout](../playground.html?example=lightning-htlc-timeout)

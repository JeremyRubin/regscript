# Transaction introspection in Register Script

RegScript can already enforce a vault and carry contract state between
transactions. For a vault, the proposed Tapscript opcodes are more compact
than reconstructing the full signature digest in RegScript. A digest that
covers CTV's fields changes the comparison for the withdrawal itself.

## Script size and cost

Each cell shows **program bytes + other witness bytes = total bytes**.
Other witness bytes cover the arguments, control block and framing. The
last column adds the trigger and withdrawal totals for the contract
inputs alone. Transaction outputs and separate fee inputs add weight
outside this comparison.

| Vault design | Trigger | Delayed withdrawal | Recovery | Trigger + withdrawal total |
| --- | ---: | ---: | ---: | ---: |
| RegScript today (`SIGHASH DEFAULT`) | 529 + 246 = 775 | 181 + 148 = 329 | 178 + 148 = 326 | 710 + 394 = **1,104** |
| Tapscript with proposed `OP_VAULT` and CTV | 41 + 170 = 211 | 37 + 68 = 105 | 34 + 69 = 103 | 78 + 238 = **316** |
| RegScript with `SIGHASH CTV` (sketch) | — | 40 + 37 = **77** | — | — |
| RegScript with `ANYPREVOUTANYSCRIPT` (sketch) | — | 40 + 37 = 77 before the input-count check | — | — |

The sketches size the withdrawal leaf only. A full vault would also need
its trigger to commit to the new leaf. P2MR's shorter control block gives
the CTV sketch the smaller total even with a three-byte longer program.
[Sizing details](introspection-notes.md#script-size-and-cost) ·
[Published OP_VAULT transactions](https://gist.github.com/jamesob/ad7e9b7096388eb0c8bfd34715bb87e9)

## What RegScript can do today

The program builds the outputs it wants, reconstructs the transaction
digest with those outputs, and compares it with `SIGHASH DEFAULT`.
Equality ties the witness-supplied fields and the program's chosen outputs
to the actual spend. [Digest reconstruction](introspection-notes.md#reconstructing-the-transaction-digest)

- **Trigger.** The hot key chooses a payout. The script constructs a pending output with a delayed withdrawal leaf and the original recovery leaf. [Run the trigger](../playground.html?example=introspection-vault-trigger)
- **Withdraw.** After six blocks, the pending funds can go to the chosen payout. [Run the withdrawal](../playground.html?example=introspection-vault-withdraw)
- **Recover.** Either the vault or the pending output can pay the fixed cold destination immediately. [Run recovery](../playground.html?example=introspection-vault-recover)

`OP_VAULT` does the leaf replacement and value accounting inside one
opcode, and the Tapscript withdrawal checks a delay and a CTV hash. In
the current RegScript vault, the trigger carries most of the withdrawal
program as a literal, and the withdrawal rebuilds a digest that commits
to the funding coin. Those are the main reasons the Tapscript vault is
smaller in this comparison. [BIP 345](https://bitcoin.org/bip/345/)

## NOINPUT and CTV digests

Once the trigger chooses the payout and amount, the withdrawal can use
an exact transaction template. A hypothetical `SIGHASH CTV` could return
that template's BIP 119 hash directly.

```text
TIMELOCK REL_BLOCKS b6
SIGHASH r0 CTV
VERIFY_EQUAL r0 <template_hash>
```

The CTV hash fixes the outputs, input count, input index and sequences.
It leaves the funding outpoint and amount outside the digest. The trigger
still needs to enforce the amount it sends to the pending output.
[BIP 119](https://bitcoin.org/bip/119/)

The NOINPUT family makes a different trade. `ANYPREVOUT` still binds the
executing leaf, which creates a hash cycle if the leaf embeds its own
expected digest. `ANYPREVOUTANYSCRIPT` permits the same short sketch, but
two compatible inputs could both count the same payout. The 77-byte
estimate for that mode therefore needs a separate one-input check to match
the vault's policy. [BIP 118](https://bitcoin.org/bip/118/) ·
[Field comparison and exact hashes](introspection-notes.md#noinput-and-ctv-digests)

## Two ways to carry state

- **State in the output commitment.** The RegScript counter advances from 41 to 42 by replacing a sibling leaf. Its program and other witness total 606 bytes. The compact CCV sketch uses 58 bytes and funds fees separately. [Run the counter](../playground.html?example=introspection-matt-counter) · [CCV comparison](introspection-notes.md#compact-ccv-counter)
- **State in a caboose.** RegScript reads the old counter through the parent TXID and writes the new counter to `OP_RETURN`. The example is 197 vB. The published 309 vB `OP_CAT` example uses a P2WSH state output and a Schnorr check to bind the transaction. [Run the caboose](../playground.html?example=introspection-caboose-counter) · [Signet comparison](introspection-notes.md#published-op_cat-caboose)

## The remaining cost is the trigger

With the program included, the CTV sketch saves **28 bytes** on the
fixed withdrawal and keeps the one-input rule. To beat the published
Tapscript pair, a redesigned RegScript trigger would need to fit its
program and other witness in **under 239 bytes combined**.

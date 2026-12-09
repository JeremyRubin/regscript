# Congestion control for Bitcoin's post-quantum migration

Suppose 800 wallets each have an old coin they want to move to a
post-quantum (PQ) address. An ordinary batch spends 800 inputs and
creates 800 outputs in the same block. With RegScript, that first
transaction could spend the same 800 inputs into a single output. Its
spending program commits to a tree of transactions that can pay each
wallet its agreed amount at its own PQ address. Once the funding batch
confirms, the old coins have been spent and the payouts are fixed.
Wallets can create their individual outputs as they need them.
[The original CTV congestion-control design][congestion]

This would require both P2MR and RegScript to be active and wallets
that can verify the payout tree before signing. [RegScript draft][regscript]

## How RegScript fixes the payouts

Start with the final outputs. Each wallet supplies a scriptPubKey and
checks the amount it will receive after fees. For example, a wallet
could supply a Pay-to-Merkle-Root (P2MR) output whose only spending path
verifies an SLH-DSA signature. Every intermediate output is also P2MR,
with a RegScript leaf that allows only the next split. The split can
create more covenant outputs, final PQ outputs, or both. A batch of
four payouts could look like this.
[BIP 360][p2mr] · [SLH-DSA in RegScript][slh]

```text
legacy inputs → funding transaction → root covenant output
                                      ├─ left covenant output
                                      │  └─ split → A, B (PQ outputs)
                                      └─ right covenant output
                                         └─ split → C, D (PQ outputs)
```

Build the tree from the bottom up. Each split's program commits to the
hash of its ordered outputs, including the amounts and scriptPubKeys.
That program determines the scriptPubKey of the output that funds the
split. By the time the wallets sign the funding transaction, each can
verify how its payout follows from the root and keep the programs,
amounts, and sibling output commitments it needs to publish its branch.
Anyone with the data can publish a split. Doing so only advances the
agreed payouts. The wallets sign the funding transaction with their old
keys, while only the recipients' PQ keys can spend the final payouts.

The current RegScript draft implements this kind of check through
`SIGHASH DEFAULT`. For a one-input split, the spender supplies the
outpoint, spent amount, spent scriptPubKey, and executing leaf hash. The
program combines those fields with the committed output hash and the
prescribed version, locktime, and sequence to reconstruct the digest.
It compares the result with the digest of the actual transaction. A
different destination, amount, or extra output changes the digest and
fails the check. The program can also enforce the expected funding
amount so the split pays its intended fee. The existing vault uses the
same digest reconstruction to constrain its payout. An optional
`SIGHASH CTV` mode would shorten the check by returning a template hash
directly. That mode is a design sketch in the introspection guide.
[Vault walkthrough][introspection] · [Digest layout][digest] · [BIP 119][ctv]

## What moves out of the urgent window?

Take the 800-wallet example and assume native P2WPKH inputs with a
108-byte witness each and 34-byte P2MR scriptPubKeys. Each old input
costs 272 weight units (WU), including the witness. Each new output
costs 172 WU for its amount, script length and scriptPubKey.
[BIP 141 weight rules][segwit] · [P2MR output encoding][p2mr]

| Funding transaction | Old inputs spent | Outputs created | Weight |
| --- | ---: | ---: | ---: |
| Direct batch | 800 | 800 | 355,258 WU |
| Covenant batch | 800 | 1 | 217,822 WU |

In this example, **39% less weight** confirms the same 800 legacy
spends. At the same block-weight allocation, that puts about **1.63×
as many old inputs** behind PQ spending conditions during the migration
window. The legacy signatures still account for most of the initial
weight. Later splits pay for their own inputs and witnesses as well as
their outputs. If the full tree is expanded, it uses more total block
space than the direct batch. A recipient who needs an independent
output can expand their branch while other subtrees stay unspent.

## What it takes to migrate the old UTXO set

Wallets can run many such batches independently and prioritize coins
whose public keys are already exposed. Every legacy UTXO still needs a
valid spend under its existing rules. Owners can consolidate coins they
control into a single PQ output directly. The tree helps when the batch
must preserve many independent payouts. Coins whose owners cannot
produce a valid spend, including coins with lost keys, remain subject to
their original rules. Proposals such as BIP 361 address the separate
question of how Bitcoin might sunset legacy signatures.
[Public-key exposure in BIP 360][p2mr] · [BIP 361][sunset]

The funding batch must confirm while its legacy authorization is still
secure. Until then, exposed keys can be targeted and spending a
previously hidden key can reveal it in the mempool. After sufficient
confirmation, a tree whose every path is either a hash-enforced split
or PQ-authorized can be expanded without using the old keys again. That
gives wallets two deadlines. Get the vulnerable inputs confirmed early,
then create independently spendable outputs when the owners need them.

Wallets need the redemption data before they sign and must keep it
available until they claim. They also need a fee plan for the funding
transaction and each split. With fixed input and output amounts, a
split's fee is fixed. A recipient may be able to pay for a split through
a higher-fee descendant, subject to package relay and mining policy.
With a shallower tree, a wallet needs fewer transactions to reach its
payout, but each split creates more outputs together.
[Redemption and fee tradeoffs][congestion]

[congestion]: https://rubin.io/bitcoin/2021/12/09/advent-12/
[regscript]: ../register-script.md
[p2mr]: https://bips.dev/360/
[slh]: ../slh-dsa-sha2-128s-script.md
[introspection]: ../web/editor/introspection.md
[digest]: ../web/editor/introspection-notes.md#reconstructing-the-transaction-digest
[ctv]: https://bips.dev/119/
[segwit]: https://bips.dev/141/#block-size
[sunset]: https://bips.dev/361/

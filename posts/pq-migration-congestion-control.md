# Congestion control for Bitcoin's post-quantum migration

Suppose 800 wallets each want to move a coin to a post-quantum (PQ)
address. A direct batch spends 800 inputs and creates 800 outputs at
once. A RegScript batch could spend the same inputs into one output.
Its program fixes the amount and address for each eventual payout.
After the batch confirms, each wallet can create its own output when
it needs to spend it.
[The original CTV congestion-control design][congestion]

The design assumes that P2MR and RegScript are active and that each
wallet checks its payout before signing. [RegScript draft][regscript]

## How RegScript fixes the payouts

Start with the final payouts. Each wallet supplies its output script
(`scriptPubKey`) and checks the amount after fees. For example, the
wallet could use a Pay-to-Merkle-Root (P2MR) output that requires an
SLH-DSA signature. Each intermediate output has a RegScript program
that allows exactly one split. A split can pay recipients directly,
create more outputs with fixed splits, or do both. Here is a tree
that pays four wallets.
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

For a split with one input, the spender supplies the outpoint, spent
amount, spent script, and executing leaf hash. The program combines those
fields with the agreed output hash, version, locktime, and sequence. It
computes the digest it expects and checks it against `SIGHASH DEFAULT`,
the digest of the actual spend. Change a destination or amount, or add
an output, and the digests differ. The program can also check the funding
amount to enforce the intended fee. The vault example uses this same
check. The introspection guide sketches a shorter check that would use
`SIGHASH CTV` to obtain a template hash directly.
[`SIGHASH` specification][sighash] · [Vault walkthrough][introspection] ·
[Digest layout][digest] · [BIP 119][ctv]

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

The first transaction uses **39% less weight** to confirm the same 800
legacy spends. At a fixed block-weight allocation, that lets wallets
move about **1.63× as many old inputs** behind PQ spending rules in that
window. The legacy signatures still account for most of the first
transaction’s weight. Each later split adds its own inputs, witnesses,
and outputs. Publishing the whole tree uses more block space overall
than the direct batch. A recipient who needs an independent output can
publish their branch while the rest of the tree stays unspent.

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
[sighash]: ../register-script.md#op-sighash
[p2mr]: https://bips.dev/360/
[slh]: ../slh-dsa-sha2-128s-script.md
[introspection]: ../web/editor/introspection.md
[digest]: ../web/editor/introspection-notes.md#reconstructing-the-transaction-digest
[ctv]: https://bips.dev/119/
[segwit]: https://bips.dev/141/#block-size
[sunset]: https://bips.dev/361/

# Transaction introspection in Register Script

A vault only works if the spending program can check where the money
goes. The current RegScript draft gives the program a hash of the
transaction. That is enough to build a working vault. The cost shows up in
the witness. Triggering the vault and then withdrawing takes **1,113 bytes** across the two contract inputs. A proposed
Tapscript design does the same job in **316 bytes**.

## What RegScript can do today

The program builds the outputs it wants, reconstructs the transaction
digest with those outputs, and compares it with [`SIGHASH DEFAULT`](../../register-script.md#op-sighash).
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

## Script size and cost

Each cell shows **program bytes + other witness bytes = total bytes**.
Other witness bytes cover the arguments, control block and framing. The
last column adds the trigger and withdrawal totals for the contract
inputs alone. Transaction outputs and separate fee inputs add weight
outside this comparison.

| Vault design | Trigger | Delayed withdrawal | Recovery | Trigger + withdrawal total |
| --- | ---: | ---: | ---: | ---: |
| RegScript today (`SIGHASH DEFAULT`) | 533 + 246 = 779 | 186 + 148 = 334 | 183 + 148 = 331 | 719 + 394 = **1,113** |
| Tapscript with proposed `OP_VAULT` and CTV | 41 + 170 = 211 | 37 + 68 = 105 | 34 + 69 = 103 | 78 + 238 = **316** |
| RegScript with `SIGHASH CTV` withdrawal | 451 + 246 = 697 | 40 + 37 = **77** | 181 + 148 = 329, same leaf | 491 + 283 = **774** |
| RegScript with `ANYPREVOUTANYSCRIPT` withdrawal | 479 + 246 = 725 | 40 + 37 = 77 before the input-count check | 181 + 148 = 329, same leaf | 519 + 283 = 802 before the input-count check |

The last two rows size redesigned triggers and hypothetical withdrawal
modes in the earlier flat encoding. The triggers build the shorter leaf and still use `DEFAULT` to
check the pending output's amount and script. P2MR's shorter control
block gives the CTV withdrawal a smaller total than Tapscript's.
[Sizing details](introspection-notes.md#script-size-and-cost) ·
[Published OP_VAULT transactions](https://gist.github.com/jamesob/ad7e9b7096388eb0c8bfd34715bb87e9)

## NOINPUT and CTV digests

Once the trigger chooses the payout and amount, the withdrawal can use
an exact transaction template. A hypothetical `SIGHASH CTV` could return
that template's BIP 119 hash directly.

```text
TIMELOCK REL_BLOCKS b6;
SIGHASH r0 CTV;
VERIFY_EQUAL r0 <template_hash>;
```

The CTV hash fixes the outputs, input count, input index and sequences.
It leaves the funding outpoint and amount outside the digest. The trigger
computes the payout amount after both fees and inserts the resulting
template hash into the withdrawal leaf.
[BIP 119](https://bitcoin.org/bip/119/) ·
[Trigger and recovery sizing](introspection-notes.md#sizing-the-trigger-and-recovery)

The NOINPUT family makes a different trade. `ANYPREVOUT` still binds the
executing leaf, which creates a hash cycle if the leaf embeds its own
expected digest. `ANYPREVOUTANYSCRIPT` permits the same short sketch, but
two compatible inputs could both count the same payout. The 77-byte
estimate for that mode therefore needs a separate one-input check to match
the vault's policy. [BIP 118](https://bitcoin.org/bip/118/) ·
[Field comparison and exact hashes](introspection-notes.md#noinput-and-ctv-digests)

Recovery keeps the existing `DEFAULT` leaf so it can return the actual
balance minus the fee from either output. A CTV recovery with a fixed
payout could use **37 + 37 = 74 bytes**. That design would need a payout
template for each funded amount. The vault and pending output in this
example have different balances.

## Reusing the authenticated P2MR path

The depth-one trigger can read its recovery sibling from the control
block with a hypothetical `GETP2MRPATH`. It then hashes the replacement
leaf with that sibling using P2MR's sorted `TapBranch` rule. Today's
`PATH` reads siblings from the witness stream and uses an indexed hash
format for a different kind of Merkle tree.
[BIP 360](https://bitcoin.org/bip/360/#script-validation) ·
[RegScript `PATH`](../../register-script.md#addressed-hashing)

| CTV vault sketch | Trigger program + other witness | Trigger + withdrawal total |
| --- | ---: | ---: |
| Literal recovery hash and scripted branch hash | 451 + 246 = 697 | 774 |
| `GETP2MRPATH` and scripted branch hash | 420 + 246 = 666 | 743 |
| `GETP2MRPATH` and native `TAPBRANCH` | 330 + 246 = 576 | 653 |
| `REPLACERELATIVEATDEPTH` returning the new root | 326 + 246 = 572 | 649 |

Reading the path saves **31 bytes** by removing the embedded sibling hash.
A generic `TAPBRANCH` saves another **90 bytes** by doing the sort and
tagged hash in one instruction. `REPLACERELATIVEATDEPTH` combines the
path read and fold, saving **4 more bytes** at depth one. It also handles
deeper trees by folding the remaining path in the validator.
[Encoding and scope assumptions](introspection-notes.md#sizing-the-p2mr-path-operations)

## Reading transaction fields by index

A `TXGET dst field [index]` family could expose the transaction's version,
locktime and counts, plus individual input and output fields. The vault
could read the spent amount, subtract its fee, and compare the result
and the new P2MR script with output zero.

```text
TXGET r1 INPUT_AMOUNT b0;
# Compute the expected amount in r6 and the expected scriptPubKey in r7.
TXGET r8 OUTPUT_SCRIPT b0;
VERIFY_EQUAL r8 r7;
TXGET r8 OUTPUT_AMOUNT b0;
VERIFY_EQUAL r8 r6;
```

| CTV vault sketch | Trigger program + other witness | Recovery program + other witness | Trigger + withdrawal total |
| --- | ---: | ---: | ---: |
| Path reuse with digest reconstruction | 330 + 246 = 576 | 181 + 148 = 329 | 653 |
| Path reuse with `TXGET` | 290 + 135 = **425** | 132 + 37 = **169** | **502** |

Direct reads save **151 bytes** on the trigger, including the 111 bytes
of witness data it previously needed for digest reconstruction. The
trigger still signs `SIGHASH DEFAULT`. Both paths retain the one-input
rule so two inputs cannot count the same payout. The same getters could
also give the caboose its parent outpoint or the counter its spent
scriptPubKey. [Selectors, checks and sizing assumptions](introspection-notes.md#sizing-indexed-transaction-reads)

## Two ways to carry state

- **State in the output commitment.** The RegScript counter advances from 41 to 42 by replacing a sibling leaf. Its program and other witness total 600 bytes. The compact CCV sketch uses 58 bytes and funds fees separately. [Run the counter](../playground.html?example=introspection-matt-counter) · [CCV comparison](introspection-notes.md#compact-ccv-counter)
- **State in a caboose.** RegScript reads the old counter through the parent TXID and writes the new counter to `OP_RETURN`. The example is 198 vB. The published 309 vB `OP_CAT` example uses a P2WSH state output and a Schnorr check to bind the transaction. [Run the caboose](../playground.html?example=introspection-caboose-counter) · [Signet comparison](introspection-notes.md#published-op_cat-caboose)

## What OP_VAULT charges for the extra work

BIP 345 gives `OP_VAULT` a flat charge of **60 sigops-budget units**.
A nonempty Schnorr signature check costs **50**. At the maximum
Taproot depth, replacing the leaf walks **4,096 bytes of sibling
hashes** through 128 `TapBranch` hashes, then checks a new Taproot
tweak. That walk runs after the original path has already been
authenticated. BIP 345 cites a worst-case measurement of roughly two
Schnorr verifications and discounts the charge based on potential
midstate caching. [BIP 345 rationale](https://bitcoin.org/bip/345/#rationale) ·
[BIP 342 resource limits](https://bitcoin.org/bip/342/#resource-limits)

A deeper path already adds witness weight and increases the input's
sigops budget. The flat charge still prices each replacement the same
at every depth. A fixed charge for the output-key check plus a charge
per level would track the work more closely, even when the tag midstate
is cached. [Hashing and budget breakdown](introspection-notes.md#pricing-the-op_vault-tree-update)

## The remaining cost is the trigger

With direct field reads, the RegScript trigger and withdrawal total
**502 bytes**, compared with **316** for the published Tapscript pair.
The RegScript trigger still constructs the withdrawal template on chain.
`OP_VAULT` takes the template hash from the witness and combines the tree
update and value checks in one opcode. [BIP 345](https://bitcoin.org/bip/345/#op_vault-evaluation)

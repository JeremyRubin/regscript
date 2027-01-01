# Transaction introspection in Register Script

A vault commits to a payout and gives its recovery key six blocks to
intervene before the withdrawal. In the RegScript example, the trigger
and withdrawal witnesses take **780 bytes** together in raw form. The proposed
Tapscript vault takes **316 bytes** for those two inputs because its
opcodes handle the tree update and payout template directly.

## Checking a vault by reconstructing the digest

The program builds the outputs the vault allows. It combines their hash
with the transaction fields and field hashes supplied in the witness. `SIGHASH DEFAULT`
gives it the digest of the actual transaction. A match confirms that the
spender supplied the right data and is paying the outputs the vault allows.
[`SIGHASH` specification](../../register-script.md#op-sighash) ·
[Digest reconstruction](introspection-notes.md#reconstructing-the-transaction-digest)

- **Trigger.** The wallet signs with its hot key to choose a payout and
  move the funds to a pending output. That output offers a delayed
  withdrawal and an immediate recovery. [Run the trigger](../playground.html?example=introspection-vault-trigger)
- **Withdraw.** After six blocks, the pending output can pay the chosen
  destination. [Run the withdrawal](../playground.html?example=introspection-vault-withdraw)
- **Recover.** Either the vault or the pending output can pay a fixed
  recovery destination immediately. [Run recovery](../playground.html?example=introspection-vault-recover)

A second [vault trigger](../playground.html?example=introspection-vault-quine)
builds the same delayed withdrawal leaf from its own authenticated
instructions. `CODEBLOCK!` names the opening and digest check that the
trigger also executes. `DEADCODE!` holds the delay and payout instructions
needed only by the withdrawal. `SLICE ... PROGRAM` reads those four parts;
`JOIN` inserts the chosen payout key, and `SPECSTR TapLeaf` supplies the
hash tag. Step past `JOIN` in the debugger to inspect the leaf preimage.
This version saves 20 raw program bytes (274 versus 294). Compact Zstd
reduces the literal trigger to a 252-byte program item. The encoder keeps
the 274-byte version raw.
The published withdrawal fixture spends the literal trigger's output;
the new trigger signs a separate transaction with the same pending script.

`OP_VAULT` does the leaf replacement and value accounting inside one
opcode, and the Tapscript withdrawal checks a delay and a CTV hash. In
the comparison RegScript vault, the trigger carries most of the withdrawal
program as a literal, and the withdrawal rebuilds a digest that commits
to the funding coin. Those are the main reasons the Tapscript vault is
smaller in this comparison. [BIP 345](https://bitcoin.org/bip/345/)

GSR's `OP_TX` reads the spent amount, outputs, and other transaction fields
directly. The RegScript trigger still needs 104 bytes of input data in its
witness. With compact Zstd, the trigger program takes **252 bytes** in
RegScript and **339 bytes** in GSR. The 252-byte item fits a one-byte
CompactSize prefix, saving two more framing bytes. The full P2MR witnesses
take **489** and **475 bytes**, respectively. The RegScript
withdrawal stays at 247 bytes, bringing the pair to **736 bytes**.
[Witness breakdown](../size-comparison.html) ·
[GSR transaction introspection draft](https://github.com/bitcoin/bips/pull/2360)

## Script size and cost

Each cell shows **program bytes + other witness bytes = total bytes**.
Other witness bytes cover the arguments, control block and framing. The
last column adds the trigger and withdrawal totals for the contract
inputs alone. Transaction outputs and separate fee inputs add weight
outside this comparison.

| Vault design | Trigger | Delayed withdrawal | Recovery | Trigger + withdrawal total |
| --- | ---: | ---: | ---: | ---: |
| RegScript today (`SIGHASH DEFAULT`) | 294 + 239 = 533 | 106 + 141 = 247 | 109 + 141 = 250 | 400 + 380 = **780** |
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

The `ANYPREVOUT` digest includes the executing leaf. Putting the expected
digest in that leaf would make it depend on itself. `ANYPREVOUTANYSCRIPT`
allows a short withdrawal program, but two compatible inputs could both
claim the same payout. The 77-byte estimate needs an additional check that
the withdrawal has exactly one input. [BIP 118](https://bitcoin.org/bip/118/) ·
[Field comparison and exact hashes](introspection-notes.md#noinput-and-ctv-digests)

Recovery keeps the existing `DEFAULT` leaf so it can return the actual
balance minus the fee from either output. A CTV recovery with a fixed
payout could use **37 + 37 = 74 bytes**. That design would need a payout
template for each funded amount. The vault and pending output in this
example have different balances.

## Reusing the authenticated P2MR path

Use [`LOADPATH`](../../register-script-introspection.md#authenticated-script-paths) to replace the contents of a `u256` bank of at least
128 slots with the selected siblings. `COUNT` then gives the depth.
`PATH TAPBRANCH` consumes siblings from the front. A partial fold
leaves the suffix available for a replacement subtree until the next
load. The estimates below describe an earlier design with individual
sibling reads.

The depth-one trigger can read its recovery sibling from the control
block with a hypothetical `GETP2MRPATH`. It then hashes the replacement
leaf with that sibling using P2MR's sorted `TapBranch` rule. Addressed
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

Use [`TXGET`](reference.md#transaction-fields-and-hashing) for version,
locktime, counts and individual input and output fields. The vault
can read the spent amount, subtract its fee, and compare the result
and the new P2MR script with output zero.
[Field semantics and prices](../../register-script-introspection.md#indexed-transaction-fields)

For a transaction-wide fee cap, the [signed fee limit](https://jeremyrubin.github.io/regscript/playground.html?example=fee-limit)
reads `SPENDING_TOTAL` and `TX_FEE` without indices. The vault below
still checks an individual output because it requires a specific
recipient and value.

```text
TXGET r1 INPUT_AMOUNT b0;
CONST r2 0xe803;
UNPACK r2 r2 ule;
LT r3 r2 r1;
VERIFY r3;
SUB r6 r1 r2;
# Build the expected scriptPubKey in r7.
TXGET r8 OUTPUT_SCRIPT b0;
VERIFY_EQUAL r8 r7;
TXGET r8 OUTPUT_AMOUNT b0;
VERIFY_EQUAL r8 r6;
```

With these indexed reads, the trigger would take an estimated **454 raw
witness bytes**, the withdrawal **153** and recovery **151**. The
trigger would still build the withdrawal leaf and hash the branch in
script. The earlier flat CTV sketch below also assumes
native path operations and a different withdrawal digest.

| CTV vault sketch | Trigger program + other witness | Recovery program + other witness | Trigger + withdrawal total |
| --- | ---: | ---: | ---: |
| Path reuse with digest reconstruction | 330 + 246 = 576 | 181 + 148 = 329 | 653 |
| Path reuse with `TXGET` | 290 + 135 = **425** | 132 + 37 = **169** | **502** |

In this CTV sketch, direct reads save **151 bytes** on the trigger,
including 111 bytes of witness data in the earlier digest reconstruction. The
trigger still signs `SIGHASH DEFAULT`. Both paths retain the one-input
rule so two inputs cannot count the same payout. The same getters could
also give the caboose its parent outpoint or the counter its spent
scriptPubKey. [Selectors, checks and sizing assumptions](introspection-notes.md#sizing-indexed-transaction-reads)

## Two ways to carry state

- **State in the output commitment.** The RegScript counter advances from 41 to 42 by replacing a sibling leaf. Its program and other witness total 287 bytes. The compact CCV sketch uses 58 bytes and funds fees separately. [Run the counter](../playground.html?example=introspection-matt-counter) · [CCV comparison](introspection-notes.md#compact-ccv-counter)
- **State in a separate output.** An extra output, called a *caboose*, holds
  the counter in an `OP_RETURN` script. RegScript checks the parent
  transaction ID to verify the old value, then puts the incremented value
  in the new output. The example is 178 vB. The published 309 vB `OP_CAT`
  example uses a P2WSH state output and a Schnorr check to bind the
  transaction. [Run the caboose](../playground.html?example=introspection-caboose-counter) · [Signet comparison](introspection-notes.md#published-op_cat-caboose)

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

In the earlier CTV sketch with direct field reads, the RegScript trigger
and withdrawal total **502 bytes**, compared with **316** for the
published Tapscript pair.
The RegScript trigger still constructs the withdrawal template on chain.
`OP_VAULT` takes the template hash from the witness and combines the tree
update and value checks in one opcode. [BIP 345](https://bitcoin.org/bip/345/#op_vault-evaluation)

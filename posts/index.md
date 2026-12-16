# Articles

## Verification

- [Running the specification of a RegScript spend](running-regscript-base.md).
  See why one extra tick can make a spend fail. Then compare the results
  and running times of the different verifiers.

- [What Lean proves about the RegScript verifier](proving-the-regscript-verifier.md).
  A one-byte example from revision `e93dc658` shows how a wallet spending
  rule transfers to the C verifier.

## Language design

- [RegScript and Simplicity](regscript-vs-simplicity.md).
  A seven-byte hashlock shows what RegScript checks at runtime and
  what Simplicity fixes in the witness type.

- [RegScript vs. Great Script Restoration](regscript-vs-gsr.md).
  See why the two prototypes need different amounts of code to verify a
  SHRINCS signature, and how each charges for that work.

## Post-quantum migration

- [Congestion control for Bitcoin's post-quantum migration](pq-migration-congestion-control.md).
  See how a batch of 800 spends can use 39% less weight upfront by
  confirming one output and distributing the payouts later.

## Guides

For hands-on examples, visit the [RegScript guides](../web/guides.md).

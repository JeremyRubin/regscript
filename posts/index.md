# Learn RegScript

## Spending programs

- [Spend a coin by revealing a secret](../web/editor/reference.md)

  Read a three-instruction program, run it, then change one witness byte.

- [Trace a vault withdrawal](../web/editor/introspection.md)

  Follow the six-block delay and check the payout destination. Compare
  the witness sizes for the same spending rules.

- [Follow a Lightning payment](../web/editor/lightning.md)

  See what the program checks when a payment settles, times out, or uses
  the revocation key.

## Verification

- [How Lean checks the RegScript binary](checking-the-regscript-binary.md)

  Two spends leave zero ticks. Only one passes. Follow four bytes of
  compiled RISC-V code through both decoders, then see how the verifier
  calls the linked `memcmp` loop and turns zero into success.

- [Prove a wallet spending rule](../web/proving-safety.html)

  Use Lean to show that a spend requires a matching public key and
  signature. Try changing the signature in the browser.

- [Running the specification of a RegScript spend](running-regscript-base.md)

  See why one extra tick can make a spend fail. Then compare the results
  and running times of the different verifiers.

- [What Lean proves about the RegScript verifier](proving-the-regscript-verifier.md)

  A one-byte example from revision `e93dc658` shows how a wallet spending
  rule transfers to the C verifier.

## Language design

- [RegScript and Simplicity](regscript-vs-simplicity.md)

  A seven-byte hashlock shows what RegScript checks at runtime and
  what Simplicity fixes in the witness type.

- [RegScript vs. Great Script Restoration](regscript-vs-gsr.md)

  See why the two prototypes need different amounts of code to verify a
  SHRINCS signature, and how each charges for that work.

## Post-quantum migration

- [Congestion control for Bitcoin's post-quantum migration](pq-migration-congestion-control.md)

  See how a batch of 800 spends can use 39% less weight upfront by
  confirming one output and distributing the payouts later.

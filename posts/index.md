# Resources

## Guides

- [Proving Safety](../web/proving-safety.html).
  Follow a signed key-hash spend from a wallet’s policy to a Lean proof.
  Change a witness byte in the demo to see which check fails.
- [Transaction Introspection](../web/editor/introspection.md).
  See how a vault controls its next payout, then compare the cost of
  enforcing that rule in different versions of Bitcoin Script.

## Articles

- [Running the specification of a RegScript spend](running-regscript-base.md). Follow a hash-based spend from its witness bytes to the all-input NanoBase receipt theorem, with measured timings for scalar NanoBase, Base and C.

- [RegScript and Simplicity](regscript-vs-simplicity.md). Compare data flow, repetition and validation costs, starting with the same seven-byte hashlock.

- [Congestion control for Bitcoin's post-quantum migration](pq-migration-congestion-control.md).
  Confirm a batch of legacy spends into a single RegScript output, then
  create the individual post-quantum outputs as block space allows.
- [What Lean proves about the RegScript verifier](proving-the-regscript-verifier.md).
  A one-byte example from revision `e93dc658` shows how a wallet spending
  rule transfers to the C verifier.
- [RegScript vs. Great Script Restoration](regscript-vs-gsr.md).
  Spend the same kind of coin with two proposed Bitcoin script languages.
  See where the differences in program size and verification cost come from.

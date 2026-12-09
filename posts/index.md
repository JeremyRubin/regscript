# Resources

## Guides

- [Proving Safety](../web/proving-safety.html).
  Follow a signed key-hash spend from a wallet’s policy to a Lean proof.
  Change a witness byte in the demo to see which check fails.
- [Transaction Introspection](../web/editor/introspection.md).
  See how a vault controls its next payout, then compare the cost of
  enforcing that rule in different versions of Bitcoin Script.

## Articles

- [Congestion control for Bitcoin's post-quantum migration](pq-migration-congestion-control.md).
  Confirm a batch of legacy spends into a single RegScript output, then
  create the individual post-quantum outputs as block space allows.
- [What Lean proves about the RegScript verifier](proving-the-regscript-verifier.md).
  Prove a spending rule once, then use it with the optimized C verifier.
  A one-byte example shows how the proof connects the two.
- [RegScript vs. Great Script Restoration](regscript-vs-gsr.md).
  Spend the same kind of coin with two proposed Bitcoin script languages.
  See where the differences in program size and verification cost come from.

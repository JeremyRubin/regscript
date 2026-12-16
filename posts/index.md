# Articles

## Verification

- [Running the specification of a RegScript spend](running-regscript-base.md). Why must two verifiers agree on the work charged as well as whether a spend passes? Follow a hash chain through the proof and compare execution times.

- [What Lean proves about the RegScript verifier](proving-the-regscript-verifier.md).
  A one-byte example from revision `e93dc658` shows how a wallet spending
  rule transfers to the C verifier.

## Language design

- [RegScript and Simplicity](regscript-vs-simplicity.md). Compare data flow, repetition and validation costs, starting with the same seven-byte hashlock.

- [RegScript vs. Great Script Restoration](regscript-vs-gsr.md).
  Spend the same kind of coin with two proposed Bitcoin script languages.
  See where the differences in program size and verification cost come from.

## Post-quantum migration

- [Congestion control for Bitcoin's post-quantum migration](pq-migration-congestion-control.md).
  Confirm a batch of legacy spends into a single RegScript output, then
  create the individual post-quantum outputs as block space allows.

## Guides

For hands-on examples, visit the [RegScript guides](../web/guides.md).

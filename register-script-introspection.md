# Direct transaction reads in RegScript

This opt-in extension draft lets a covenant inspect a selected input
or output. A vault can check output zero without supplying the rest
of the transaction in its witness or reconstructing the signature
message. [Vault example and size estimates](web/editor/introspection.md#reading-transaction-fields-by-index)

## Scope and deployment

The names here describe operations in the
[executable model](lean/RegScript/Extensions/TxGet.lean). The draft
assigns no wire opcodes. The base assembler, release verifier and
release proofs cover the [base language](register-script.md). A
future assignment in `0xda` must use a reserved `SUCCESS` encoding.
Before activation that marker can accept an entire leaf during
scanning. Wallets must wait for activation before relying on a check.

Apply the base destination and operand rules. Read the sources before
writing any destination. Prices below include dispatch and use
`U(n) = ceil(n / 8)`. Debit the executing input before doing priced
work. An insufficient balance fails that input. An input inspecting
many outputs may need an explicit `BUDGET`. Those outputs supply no
ticks. [Work accounting](register-script.md#work-accounting)

## Indexed transaction fields

`TXGET dst field [index]` reads the transaction being validated,
the previous outputs it spends, the current input index and the
presence of its annex. The current index selects an existing input.
The operation cannot read any other input's witness. The selected
field determines whether the index is present.

| Field | Index | Result |
| --- | --- | --- |
| `VERSION`, `LOCKTIME` | None | Four transaction bytes in wire order |
| `INPUT_COUNT`, `OUTPUT_COUNT` | None | Count as four little-endian bytes |
| `INPUT_INDEX` | None | Current index as four little-endian bytes |
| `HAS_ANNEX` | None | One byte, `01` if present, `00` otherwise |
| `INPUT_PREVOUT` | Input | 32-byte transaction ID in wire order followed by the four-byte little-endian output index |
| `INPUT_SEQUENCE` | Input | Four-byte little-endian sequence |
| `INPUT_AMOUNT`, `INPUT_SCRIPT` | Input | Amount or scriptPubKey of the spent output |
| `OUTPUT_AMOUNT`, `OUTPUT_SCRIPT` | Output | Amount or scriptPubKey of the new output |

Indices start at zero. Use a base
[word source](register-script.md#arithmetic-and-comparisons) interpreted
as an unsigned integer. An out-of-range index fails. Amounts are eight
little-endian bytes in satoshis. Use `UNPACK ... ule` to turn a count,
amount or index into an arithmetic word.

A script read returns raw bytes without the CompactSize prefix. An
empty script yields the empty string. A script longer than 520 bytes
fails that read, including a large `OP_RETURN` script or a legacy
script. Other selectors, including that output's amount, still work.
No selector implicitly hashes a large script.

For a result of `n` bytes, charge `1 + U(n)` ticks. The host should
index its already parsed transaction and spent outputs directly and
check a borrowed span's length before copying. Rescanning from the
start for each index could make a loop over outputs quadratic.
A host unable to supply validated data must report an operational
failure separately from a missing index.

## Example

Suppose `r6` holds the expected eight-byte wire amount and `r7` the
expected scriptPubKey. This fragment checks the first output.

```text
TXGET r8 OUTPUT_AMOUNT b0;
VERIFY_EQUAL r8 r6;
TXGET r8 OUTPUT_SCRIPT b0;
VERIFY_EQUAL r8 r7;
```

For a 34-byte script the two reads cost eight ticks together. The two
comparisons cost another eight ticks. The fragment leaves every other
output unconstrained. A single-input vault can also check `INPUT_COUNT`
against `01000000`. Otherwise two inputs could count the same payout.

## Verification

[TxGet.lean](lean/RegScript/Extensions/TxGet.lean) uses the same
transaction types and wire encoders as the
[signature message](lean/RegScript/Transaction.lean).
`read_iff` checks the selected bytes, value bound and exact price.
The indexed-read theorems cover missing inputs and outputs. Vectors
exercise 520- and 521-byte scripts and the independent amount read.
The model specifies field values on a validated transaction. Host
indexing performance and integration with the bytecode scanner remain
open.

```sh
cd lean
lake build RegScript.Extensions.TxGet
```

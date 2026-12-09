```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Compressed Tapleaf
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

> **Historical design study.** The candidate suite uses [Register Script](../register-script.md).

## Abstract

This proposal defines a compressed Script encoding for a new P2MR Tapleaf
version. A wallet places the encoded Script in the ordinary Script witness
item. A validator checks the encoding and its exact expanded length before
decompressing it, then executes the resulting Script under tapscript rules.
The codec copies ordinary bytes and uses an escape marker for static repeated
byte sequences and optional iteration-index pushes. These are compression
instructions, not runtime Script opcodes.

The P2MR TapLeaf commits to the **encoded** item. An output therefore commits
to one representation of its Script before funding. A different encoding,
even if it expands to the same Script, changes the TapLeaf hash and cannot
spend that output under its original commitment.

The PQ suite retains this draft as an explored alternative for ordinary
stack Script. The suite's signature applications all use native register
loops. The stack codec, its accompanying stack opcodes and its work
schedule are outside the proposed PQ deployment.
[Suite scope and design comparison](../README.md)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

Hash-based signature verifiers repeat hash-chain, Merkle-path, and tree-layer
programs. Literal unrolling pays for every identical copy. A compressed
Tapleaf lets each input carry its own compact Script while preserving ordinary
witness relay and a stable WTXID through block construction. It requires no
block-local prefix cache, publisher input, cross-transaction ordering, or
persistent consensus dictionary. The leaf is general: other Scripts with
repeated byte sequences may use it too.

The decoder works on encoded bytes before Script parsing. It can therefore
repeat a fragment inside what becomes a Script data push. The resulting
Script is still subject to the ordinary push and opcode rules. This proposal
does not define a cryptographic opcode, signature scheme, or runtime loop.

## Specification

### Scope and activation

The rules apply only to a newly assigned even P2MR leaf version
`V_COMPRESSED` (value to be assigned). The control byte is
`V_COMPRESSED | 1`, following P2MR's control-block parity rule. The path
contains zero through 128 sibling hashes. At depth zero the one-byte
control block authenticates the encoded Script directly against the
output's TapLeaf commitment. The same decoding and execution rules apply
at every depth. [BIP 360 depth-zero proposal](https://github.com/bitcoin/bips/pull/2388)

Basic P2MR script-path witnesses have the form:

```
<initial stack elements...> <encoded_script> <control_block> [annex]
```

The final optional annex is identified and removed as in BIP 341. The
encoded Script `e` is the penultimate remaining item. All preceding items
form the initial Script stack. This uses BIP 360's ordinary one-item Script
witness form.

Prior to activation of `V_COMPRESSED`, a P2MR validator authenticates the
encoded item through TapLeaf but skips execution of this unknown leaf version.
Users must not fund outputs relying on compression before its activation.

### Compression format

The encoded item `e` is a byte sequence. The marker byte `0xc0` has the
following meanings in `e`; any other byte copies directly into the expanded
Script. The `0xc0` value is a proposed encoding byte, not a Script opcode
assignment. Every literal occurrence of `0xc0`, including one in Script push
data, must be escaped as `c0 00`.

| Encoded bytes | Expansion |
| --- | --- |
| Byte other than `0xc0` | That byte |
| `c0 00` | One literal `c0` byte |
| `c0 01 depth` | A minimal ScriptNum push of the selected iteration index |
| `c0 CompactSize(r) CompactSize(b) body`, `2 <= r <= 256` | Decode the `b`-byte body recursively and emit it `r` times |

All `CompactSize` values must be minimal. Counts 2 through 252 use one byte;
counts 253 through 256 use `fd` followed by the count as a little-endian
16-bit integer. After the marker, `00` escapes a literal marker and `01`
introduces a counter depth; neither is a repeat count. `fe` and `ff` cannot
encode a permitted repeat count. A lone marker, a missing counter depth, a
truncated body, or bytes left unparsed within a body invalidate the encoding.
The top-level encoded sequence may be empty; it then expands to empty Script.
Any length arithmetic overflow beyond `2^64 - 1` invalidates the encoding.

The repeat body must have `b > 0` and a nonzero expanded length. At most four
repeats may be active while decoding; a top-level repeat has depth one.
Neither a repeat count nor a counter depth can be changed by Script at
runtime. A body may itself contain repeats, counter markers, and escaped
literal marker bytes. It may start or end inside what becomes a Script push;
only the complete expanded result is parsed as Script.

The counter depth is one unsigned byte. Depth zero selects the innermost
active repeat, one its parent, and so on. An absent selected repeat makes the
encoding invalid. In a repeat with count `r`, iteration indices are
zero-based, from `0` through `r-1`. The counter marker emits the minimally
encoded Script instruction that pushes that nonnegative ScriptNum: `OP_0`
for zero, `OP_1` through `OP_16` for 1 through 16, a one-byte data push
for 17 through 127, and a two-byte data push for 128 through 255. The
counter is substituted during decompression; there is no runtime `OP_CTR`.
If the marker appears inside a Script data push, its generated bytes simply
become part of that data. It affects the stack only at an opcode boundary.

```text
P(0)        = 00
P(i), 1..16 = byte(0x50 + i)
P(i), 17..127 = 01 || byte(i)
P(i), 128..255 = 02 || byte(i) || 00
```

The bytes produced by `c0 00` may themselves be interpreted as an
`OP_SUCCESSx` opcode when the expanded Script is parsed, or as push data if
they fall within a Script push. The compressed marker is never passed to the
Script interpreter as a marker.

### Decompression and validation

Let `E = len(e)` and `s = Decompress(e)`. Let `L = len(s)`. Let `w` be the
serialized byte length of this input's **physical** witness, including the
item count, item-length prefixes, encoded Script item, control block,
initial stack, and any annex. Reconstructed bytes never add to `w` or
block weight.

Validation performs these steps in order:

1. Apply the ordinary P2MR witness, annex, control-block, and leaf-version
   checks.
2. Parse the entire compressed item, checking marker syntax, nesting, and
   counter scope. Compute its exact expanded length with checked arithmetic,
   without enumerating nested repeat copies. Reject the encoding errors above.
3. Reject if `max(0, L - E) > w`. This check precedes any allocation or
   emission of expanded Script bytes.
4. Compute the P2MR TapLeaf hash from the **encoded** item:

   ```
   k0 = hash_TapLeaf(V_COMPRESSED || CompactSize(E) || e)
   ```

   Combine `k0` with the control block's Merkle path and require the result to
   equal the P2MR witness program, using the basic P2MR rules.
5. Stream or materialize `s`. Parse its opcodes as BIP 342 does, including
   opcodes in unexecuted branches. Reject if more than `w` opcode positions
   would be decoded. Apply BIP 342's malformed-push and `OP_SUCCESSx` rules to
   `s`, not to `e`.
6. If no `OP_SUCCESSx` terminates validation, apply BIP 342's initial-stack,
   execution, clean-stack, and physical-witness sigops-budget rules to `s`.
   The ordinary BIP 342 budget is `50 + w`, debited by 50 for each executed
   signature opcode with a nonempty signature. If the later cryptographic
   opcodes activate, their specified charges and existing signature-opcode
   charges draw from the [one shared counter](resource-accounting.md).

Counter pushes have variable byte length, so repeat preflight cannot simply
multiply one fixed body length by `r`. Let `p(i)` be the encoded byte length
of the ScriptNum push for index `i`: one for `0..16`, two for `17..127`,
and three for `128..255`. For a count `r`, the exact total length of its
generated index pushes is:

```text
S(r) = min(r,17) + 2*max(0,min(r,128)-17) + 3*max(0,r-128)
```

A preflight parser can represent each body's length as a constant plus a
coefficient of `p(i)` for each active enclosing repeat index. When folding a
repeat, it multiplies the constant and outer coefficients by `r`, and adds
the coefficient of the current index times `S(r)` to the constant. All
arithmetic is checked for overflow. This computes exact `L` without visiting
the potentially exponential number of nested copies. An implementation may
use any equivalent exact and bounded method.

The `OP_SUCCESSx` shortcut cannot bypass compressed-item syntax, the
expansion allowance, or TapLeaf authentication. Once the expanded Script
reaches an `OP_SUCCESSx`, later expanded bytes need not be parsed as Script
under BIP 342. The compressed item itself must still be entirely well formed.
Future opcodes activated for this leaf version must specify their own
resource charges.

The decoded Script determines all instruction boundaries, conditional
execution, and `OP_CODESEPARATOR` positions. Each repeated copy contributes
its own opcode positions. For BIP 342 signature checks, `codesep_pos` is the
position in the **expanded** opcode sequence, counting parsed but unexecuted
branches. The tapscript signature message uses `k0`, the TapLeaf hash of the
encoded item, along with that expanded `codesep_pos` and the normal annex
commitment. Other BIP 342 signature-message fields are unchanged.

An implementation may stream decompression into the opcode scanner and
Script interpreter. It may materialize `s` if it respects the length bound.
TapLeaf hashing uses `e` directly. Neither method changes validation
results.

### Resource bounds

Because `e` is part of the serialized witness, `E <= w`. The expansion rule
therefore implies `L <= E + w <= 2w`. Summing over all inputs in a
4,000,000-weight-unit block bounds expanded Script bytes from this leaf to at
most 8,000,000. The opcode-position rule implies at most 4,000,000 decoded
positions across such inputs. These bounds are additional to block weight;
they do not change how fees or weight are calculated.

Length preflight visits each encoded byte at most a bounded number of times
because nesting depth is limited. The counter calculation above avoids
iterating the product of nested repeat counts. A nonempty expanded body
prevents zero-output iterations. Streaming decompression emits at most `L`
bytes. These facts bound decoding work by encoded plus expanded size.

The limits above do not price a future opcode that performs multiple hashes
internally. Each such opcode needs a deterministic, physically funded execution
charge specified by its own activation proposal and debited before the work is
performed. When a shared work budget activates, it must charge existing hash
operations in the leaf as well as new operations, so mixed programs draw on
one counter. The numeric expansion and opcode ratios in this draft require
adversarial block benchmarks before activation.

## Rationale

The byte-level codec preflights compression without parsing Script pushes.
It permits repeats within pushed data, at the cost of one extra encoded byte
for each literal `0xc0`. For uniformly random data, this averages one extra
byte per 256 bytes. An opcode-boundary macro would leave random push data
untouched but would need to parse pushes during preflight and could no
longer repeat a fragment within one push. The byte-level rule keeps
compression syntax independent of Script syntax.
If `OP_CAT` activates in the future, a Script could assemble some repeated
stack data at runtime. It could not turn assembled bytes into instructions
that the current Script execution then runs, so compressed verifier code
still serves a separate use.

The counter marker is opt-in. Automatically pushing an index for every
repeated copy would change existing bodies' stack behavior and spend opcode
positions even when the index is unused. A flag on a repeat would avoid
unused pushes but still make every copy of a flagged body manage the value.
The counter marker adds a push only where requested and supports enclosing
indices with one depth byte. Substitution during decompression avoids
retaining repeat frames in the Script interpreter. Ordinary `OP_ADD` can
track executed iterations, but a static index remains the same even if
conditional execution skips arithmetic in an earlier copy.

The [Compressed Tapleaf measurements](compact-fips205.md) exercise
these bounds with repeated FORS trees and hypertree layers.

### Comparison with reusable macros

The [reusable-macros draft][reusable-macros] defines `OP_MACRO` declarations
at the start of a committed Tapleaf 0xc2 Script and indexed `OP_CALLMACRO`
references elsewhere. Each body may reference earlier bodies. It scans the
committed Script, unrolls references before execution, and executes the
result. Like this proposal, it commits to the encoded bytes and does not
introduce runtime functions or witness-selected code.

| Design point | This byte-escape codec | Reusable-macros draft |
| --- | --- | --- |
| Repetition | An inline count copies the following byte body consecutively, at most 256 times per marker. | Named bodies can be called at nonadjacent sites and from later bodies. |
| Decode | Parse compression bytes before interpreting Script; a body may begin or end inside a Script push. | Scan Script instructions, declarations, references, and complete push boundaries before unrolling. |
| Names and dependencies | No declaration table, indices, or reference graph; nesting is limited to four repeats. | Number declarations and resolve an acyclic graph of references to earlier bodies. |
| Iteration index | An optional counter marker substitutes a static index push, including an enclosing repeat's index. | No iteration-index feature is specified; a caller can use ordinary Script arithmetic or inline constants. |
| `OP_SUCCESSx` | Validate the full compressed encoding, then scan the expanded Script under BIP 342. | The serialized scan can succeed on `OP_SUCCESSx` in an unreferenced declaration, subject to earlier scan failures. |
| Expansion limits | Require `max(0, L-E) <= w` and at most `w` decoded positions; no separate unrolling debit. | Cap unrolled Script at 4,000,000 bytes and charge BIP 440 varops for substituted instructions, references visited, and output bytes before construction. |

The macro draft computes unrolled length, substituted instruction count, and
visited reference count across its declaration graph. It then charges
`BASE * (substituted instructions + references visited) + WRITE(L)` before
building the unrolled Script. This codec needs an exact expanded length and
an expanded opcode scan, but has no declaration graph or per-reference
accounting.

One fixed count replaces a run of adjacent copies without defining a body
and naming it at every use. That makes the encoding and scan narrower, while
macros can share a body across unrelated parts of a Script. This codec also
pays for every literal `c0` escape and cannot reuse a nonadjacent body without
another copy of its encoded bytes.

The narrower feature set does not make preflight trivial. Counter pushes vary
in width with the iteration index, so their exact expanded length needs the
calculation above. The witness-relative bound permits up to twice the
physical witness size in expanded Script bytes, rather than the macro draft's
absolute per-Script cap. Both proposals need full-node validation benchmarks
for their respective worst-case programs; these limits alone do not establish
equivalent validation cost.

The encoded-item commitment has two consequences:

* Distinct encodings that expand to the same Script have distinct TapLeaf
  hashes and, ordinarily, distinct P2MR output commitments. No miner or third
  party may replace one encoding with another after funding while preserving
  the output commitment.
* A wallet can choose a compact encoding before funding, relay its final
  witness unchanged, and keep its WTXID stable through block construction.

This commitment choice permits a later soft fork using an unknown P2MR leaf
version. Existing P2MR validators already hash the encoded Script item before
skipping execution of an unknown leaf. A new validator can add decoding and
execution as restrictions on those previously valid spends. Existing P2TR
outputs and their script-path witness rules are unaffected.

An **expanded-Script commitment** would instead hash
`V_COMPRESSED || CompactSize(L) || s`. It would allow re-encoding an already
funded Script without changing its TapLeaf hash, subject to the reduced physical
sigops budget of the new witness. It also permits third-party changes to WTXID
without changing signatures. More importantly, if basic P2MR has already
activated with the ordinary encoded-item TapLeaf rule, its validators reject
such a spend at the commitment check. Expanded commitment therefore requires
co-activation with basic P2MR or a separately reserved witness version whose
old validators accept the new form. It is not this draft's rule.

## Backward Compatibility

This proposal changes no transaction, block, or witness serialization.
Existing P2TR outputs and other P2MR leaf versions retain their rules.
Basic P2MR accepts the authenticated but unknown `V_COMPRESSED` leaf without
executing it; activation adds encoding and execution restrictions to that
leaf. A wallet must wait for activation before funding an output that
depends on compressed Script execution.

## Reference Implementation and Test Vectors

The [Python decoder](../demo/inline_repeat.py) implements the byte-escape
format and preflight checks. [Codec tests](../demo/test_inline_repeat.py)
cover CompactSize boundaries, nested repeats, counters, escaping, and
invalid encodings. The [Compressed Tapleaf spend
tests](../demo/test_compact_alternatives.py) supply a signed end-to-end P2MR
transaction with an encoded leaf and a control path. These are research
models, not Bitcoin consensus implementations. Full consensus vectors
also need malformed pushes, `OP_SUCCESSx` ordering, annex handling,
failed commitments, and resource exhaustion at block limits.

## Open issues

* Allocate a leaf version and finalize its relationship to basic P2MR's
  witness layout and future opcode activations.
* Benchmark the proposed `L <= E + w` and decoded-positions `<= w` rules with
  adversarial scripts, parallel block validation, and the compressed
  signature-verification workload. A compressed Script's physical
  witness also controls its BIP 342 sigops budget.
* Implement a Bitcoin Core consensus decoder, block-validation integration,
  and full-spend consensus vectors.

[reusable-macros]: https://github.com/jmoik/bips/blob/gsr-full/bip-unknown-reusable-macros.md

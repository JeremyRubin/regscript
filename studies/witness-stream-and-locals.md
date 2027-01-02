# Witness streams and fixed locals for a full FIPS 205 spend

Packing witness data and reading it on demand reduced the experimental
stack verifier's unpadded witness by **474 bytes** and peak live Script
items from **539 to 94**. Five fixed locals on their own saved **26
program bytes**. The batched register verifier kept its **199-byte program**
and saved **460 witness bytes**. Each spend verifies a standard
SLH-DSA-SHA2-128s Pure signature on its own transaction digest.
[Stack vectors](../demo/vectors/studies/hybrid_fips205_spends.json) · [Register vectors](../demo/vectors/studies/register_stream_spends.json)

The experiments below retain their 240-byte page layout for replay.
The current Register Script draft uses one witness element for the entire
stream. Its [157-byte SLH-DSA verifier](../slh-dsa-sha2-128s-script.md)
embeds the key and reads just the 7,856-byte signature.
[Current witness format](../register-script.md#entry-and-exit)

## Matched stack experiments

All five programs use the same public key, the same 491 signature
parts and 28 auxiliary fields, and the same FIPS hash primitives. Each
was signed separately because its encoded code or leaf version changes
the TapLeaf and sighash. The baseline is 624 bytes for this key.
The earlier 625-byte stack vector needs one more literal escape.
[Stack vector](../demo/vectors/studies/compact_fips205_hints_spend.json)

| Feature | Encoded program B | Expanded B | Decoded positions | Peak live items | Signed witness B, no annex | Witness B funding every valid round count |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary stack | 624 | 5,016 | 4,381 | 539 | 9,339 | 12,788 |
| Fixed locals | 598 | 4,807 | 4,016 | 539 | 9,313 | 12,944 |
| All inputs streamed | 637 | 5,999 | 5,361 | 94 | 8,865 | 13,828 |
| All inputs streamed + fixed locals | 599 | 5,778 | 4,984 | 94 | 8,827 | 13,984 |
| Signature streamed, 28 ordinary stack arguments | 640 | 6,026 | 5,391 | 115 | 8,897 | 13,770 |

Peak live items counts main stack, altstack and occupied locals. The
validator also has the serialized witness pages. Each unpadded stack
vector passed on the first signature sampled. The last column uses the
illustrative work tariff and the analytical maximum of 3,570 WOTS+
rounds. A separate runner signs fresh transactions with the required
annex chosen before signing. [Compiler](../demo/hybrid_locals.py) · [Comparison runner](../demo/compare_hybrid.py)

### Local slots

The experimental instruction encoding is one opcode byte followed by
a slot number from 0 through 7. `LOCAL.SET` pops into the slot and
`LOCAL.GET` pushes its value. Reading an unset slot fails. Each
occupied slot counts toward the 1,000-item limit. The verifier uses
three slots for the padded seed, key/context header and digest, plus
two for the current tree and keypair addresses.

The baseline already compresses repeated stack instructions. Locals
remove 365 decoded positions, but that saves just 26 bytes on the
wire. Keeping the initial signature on the stack also keeps its peak
at 539 items. The register architecture's 199-byte program additionally
uses direct operands, register loops and implicit signature reads in
its hash instructions. [Register architecture](register-leaf-experiment.md)

### Read-only witness and mutable stack

The stream consists of canonical 240-byte witness pages. Every page
except the last is full. A nonempty stream ends with 1–240 bytes, and
an empty stream has no pages. The experiment allows up to 1,000 pages.
The Script, control block and annex sit outside the stream. An executed
`n WREAD` pushes the next 1–520 bytes as one stack item, crossing
page boundaries as needed. Overrunning the stream fails, and normal
completion requires exact consumption. Canonical pages fix the framing
of a given byte stream. The program authenticates the contents through
its key commitment and signature computation. [Cursor](../demo/witness_stream.py)

In the all-inputs layout, 8,156 payload bytes occupy 34 pages and the
working stack starts empty. Replacing 519 item lengths with 34 and
shrinking the witness item count saves 487 framing bytes. The added
reader instructions cost 13 encoded bytes. The split layout prefixes
the witness with a minimally encoded ScriptNum giving the number of
ordinary stack arguments. The 28 auxiliary items follow, then 33
pages of signature data. All 491 signature reads fit within page
boundaries. The all-inputs program has 30 reads that cross a boundary.
[Witness ordering](../demo/hybrid_stream.py)

### Effect of the work tariff

Every local access costs one model unit. Each read costs
`1 + ceil(bytes/32)` units. All five stack programs have the same
variable cost of three units per WOTS+ round. Their fixed costs, in
table order, are **2,128**, **2,284**, **3,168**, **3,324** and
**3,110** units. The split spends 58 fewer fixed units than streaming
all inputs, for 32 additional witness bytes. The larger worst-funded
witnesses follow from this pricing. Determining a tariff requires
measuring an implementation, including aligned views, crossing-page
copies and repeated short reads.

## Same register bytecode with a stream

A [follow-up pricing and vectorization experiment](chain-vectorization.md)
replays the same program with one charge per canonical page and tests a
scalar loop and a two-kernel vector map.

The register trial preserves every byte of the 199-byte program and
activates the new input interpretation in a distinct experimental leaf.
In this trial the 128-byte metadata field precedes the standard
7,856-byte signature, in FIPS order. These 7,984 bytes fill 33 full
pages and one 64-byte final page. Every register read stays within a
page. The ordinary register leaf and its stream variant therefore make
a direct comparison of the two input representations.

| Input representation | Program B | Signed witness B, no annex | Witness B funding every valid round count |
| --- | ---: | ---: | ---: |
| Framed witness items | 199 | 8,713 | 13,027 |
| Packed stream | 199 | 8,253 | 14,014 |

The stream tariff adds 987 units for 491 sixteen-byte reads and one
128-byte read. With `50 + 8253` units available, the unpadded spend
can fund at most 1,635 attainable WOTS+ rounds. The recorded signature
executed 1,620 rounds and was the **first of 304 tries** to fit.
A separate successful spend carries a 5,758-byte annex, chosen before
signing, to cover the maximum valid work. The sample count describes
this signing run. It is not a probability estimate. [Register replay](../demo/register_stream.py)

## Reproduce

Run from the repository root. The first two commands replay frozen
signatures with Python. The third requires OpenSSL with SHA2-128s.

```sh
python3 demo/compare_hybrid.py
python3 demo/register_stream.py --stream
python3 demo/compare_hybrid.py --sign-funded
```

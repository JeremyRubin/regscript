# Compact stack Script experiments for SLH-DSA-SHA2-128s

Two bounded hash operations bring the complete verifier to **625 encoded
bytes, 5,016 expanded bytes and a 9,340-byte input witness** in a signed
depth-one P2MR spend. Both operations reconstruct intermediate hash values.
Script still binds the transaction, checks the WOTS+ checksum, supplies the
hash addresses and compares the final root with the committed public key.
The signature uses the 7,856-byte Pure SHA2-128s format with the suite's
original context. [Fixed spend](../demo/vectors/studies/compact_fips205_hints_spend.json) ·
[FIPS 205, Algorithms 8, 11, 13, 17 and 20 and §11.2.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf)

The application BIP specifies a subsequent 199-byte scalar register
program. [Application BIP](../slh-dsa-sha2-128s-script.md)

## Proposed operations

All configurations start with the suite's proposed `OP_PUSHSIGHASH`,
`OP_SHA256V`, `OP_UNPACK`, and static byte-escape repeats. The following
two hash operations are used in the 625-byte stack program. Their opcode
assignments and tariffs are provisional. The single-state chain and bit
slice below are alternatives. Stack diagrams list the bottom item first.
Numeric operands use minimal ScriptNums of at most four bytes.
[Indexed hash opcode specification](indexed-sha256.md)

* **`SHA256V_CHAINS`** consumes `states... starts... prefix... lanes end width size k`.
  There are `lanes` states, the same number of starts and `k` prefix items.
  For lane `i`, take its state and iterate `j` from `starts[i]` up to,
  and excluding, `end`. Each round produces the first `size` bytes of
  `SHA256(prefix || BE(i,width) || BE(j,width) || state)`. Return one
  endpoint per lane in order. A lane starting at the end returns its
  original state. WOTS+ supplies 35 lanes, end 15, width 4 and size 16.
* **`SHA256V_PATH`** consumes `siblings... node prefix... index depth width size hash_leaf k`.
  The nearest sibling is immediately below the node. If `hash_leaf=1`,
  first hash the prefix, height zero, absolute leaf index, and node. For
  each height starting at one, the low bit of the current index determines
  child order (zero places the current node on the left). Shift the index
  right once and hash the prefix, height, shifted index and ordered pair.
  Encode both fields at each hash as `width` big-endian bytes and take the
  first `size` digest bytes. Return the root after exactly `depth` steps.
  Keeping the absolute index lets the same operation handle the FORS
  forest and each XMSS tree.

Each node and state must be exactly `size` bytes, including on zero-round
paths. The model allows 1–32 output bytes, 1–8 counter bytes, 1–64 lanes,
at most 256 rounds per lane and up to 128 path siblings. Each preimage has
at most 64 segments, at most 1,024 aggregate bytes and no segment above
520 bytes. Out-of-range indices, counters, lengths and flags fail. Each
call checks its dimensions and charges the work before hashing. The full
uncached SHA256 compression-block and segment charges apply even where an
implementation reuses the common prefix. Setup costs one unit plus one
per eight input items (rounded up), counting prefix items and states and
starts, or prefix items, node and siblings. [Hash implementation](../demo/indexed_hash.py)

A simpler alternative, **`SHA256V_CHAIN`**, takes one state, a start, a
prefix vector, and four parameters (exclusive end, counter width, result
size and prefix count). It computes the same indexed round with only the
step field. Script supplies the chain number in the prefix and calls the
operation 245 times. It can be considered independently of the batched
opcode.

An optional **`BITSLICE`** consumes `data offset width size` and returns
the selected bits in `size` big-endian bytes, right aligned and zero
extended. The offset counts from the most significant bit. Width zero
returns zeros. Both items are bounded to 520 bytes, the input range must
exist and the selected bits must fit the output. The illustrative cost is
`1 + size`. This saves code for constructing the 54-bit tree address
and its subsequent shifts. With only the two hash operations the witness
supplies the resulting byte fields and Script checks all bits, zero
padding and lengths using `UNPACK`. [Checked-field compiler](../demo/compact_fips205_hints.py)

## Signed constructions

The compact compiler consumes 491 individually checked signature parts.
A 32-byte Script literal commits to the concatenation of two constant
witness fields, `PK.seed || zero48` and `PK || Pure-prefix`. Script fixes
the latter's length to 64 before checking the commitment, which binds
the boundary and lets the same seed and header be used throughout.
It computes the two `H_msg` hashes from `R`, the committed fields and
the current Script-path sighash, then checks the supplied digest. For
each FORS path the absolute index is `tree_number * 4096 + digest_digit`.
For each XMSS layer, Script extracts the 32 message nibbles and checks
the three checksum digits and padding against their complement sum. It
uses the seven successive tree/keypair addresses, hashes the endpoints
in order, and compares the final node with the committed root. The
full signature is bound to the same Pure context as the baseline.
[Stack compiler](../demo/compact_fips205_hints.py) · [Signed tests](../demo/test_compact_alternatives.py)

Two frozen vectors replay without an annex. The keys, signature digits
and number of escaped literal bytes can differ between vectors.

| Additions to baseline | Encoded | Expanded | Physical input witness | WOTS+ rounds | Work units |
| --- | ---: | ---: | ---: | ---: | ---: |
| Indexed chains and path | 625 B | 5,016 B | 9,340 B | 1,875 | 7,753 |
| Indexed chains, path and bit slice | 387 B | 4,135 B | 8,956 B | 2,025 | 7,965 |

The second vector uses 501 initial items, peaks at 513, and decodes
3,513 opcode positions. Its Script executes seven batch chain calls and
21 path calls. The remaining work includes the two message hashes,
FORS root compression, seven WOTS public-key compressions, parsing
and transaction binding. [Fixed vector](../demo/vectors/studies/compact_fips205_spend.json)

## Cost of omitting each primitive

Each row below executed with an OpenSSL signature for its own encoded
leaf and annex, using a common public key across the comparison. The
**natural witness** counts the signature, all hints, Script, item framing
and control block before any annex. The **funded witness** includes enough
bytes for the expansion rule, decoded-position rule and the upper bound
for valid WOTS round counts. It gives a signer a size it can choose before
signing. A particular signature can require fewer bytes, as the two
frozen vectors show. Sizes can change slightly with the key.
[Comparison runner](../demo/compare_fips205.py)

| New operations actually used | Encoded B | Expanded B | Natural witness B | Funded witness B |
| --- | ---: | ---: | ---: | ---: |
| None, both loops in Script | 895 | 163,230 | 12,025 | 162,335 |
| Single-state chain only | 865 | 27,255 | 11,995 | 26,390 |
| Batched chains only | 824 | 17,462 | 11,954 | 16,638 |
| Single-state chain and path | 665 | 14,809 | 9,380 | 17,016 |
| Single-state chain, path and bit slice | 428 | 13,928 | 8,997 | 16,778 |
| Batched chains and path | 624 | 5,016 | 9,339 | 12,788 |
| Batched chains and bit slice | 551 | 12,423 | 10,842 | 13,838 |
| Path and bit slice | 451 | 127,608 | 9,020 | 127,157 |
| Bit slice only | 617 | 135,896 | 10,908 | 135,279 |
| Batched chains, path and bit slice | 387 | 4,135 | 8,956 | 12,550 |

The original reference compiler was 181,847 encoded bytes. Emitting actual
nested repeats brings even the original opcode set below 900 encoded bytes.
Its long expanded program still needs a large witness because the draft
requires `w >= L-E` and `w >= decoded_positions`. The indexed chains
remove the 3,675 static WOTS step bodies. The path operation also removes
per-parent field checks and stack shuffling from the expanded program.
With the same path and bit-slice operations, processing WOTS+ one lane
at a time saves the batched primitive at a cost of 41 encoded bytes,
9,793 expanded bytes and 4,228 witness bytes when funded for every
valid signature.

Under the illustrative tariff, the three-operation program's work is
`1890 + 3 * executed_WOTS_rounds`. Each layer executes at most 510
rounds because its message and checksum digits sum to at least 15.
Thus seven layers cost at most 12,600 work units. The initial budget is
`50 + w`, giving the 12,550-byte funded witness in the table. The
two-operation checked-field program adds 238 fixed work units. These
are model units. Setting a consensus tariff requires implementation
and block-level validation benchmarks. Changing an annex changes the
sighash, so the comparison signs again after selecting its funding.

## Literal macros and prior-byte copies

Two alternative outer encodings were tested on the compact repeat stream.
The macro version transmits a local dictionary of up to 16 literal byte
strings, followed by a stream of literals and single-byte dictionary
references. Every entry, reference, length and literal escape counts.
Entries contain raw bytes and cannot call each other. The copy version
uses literal runs and bounded backward references to already decoded
bytes. Both reconstruct the ordinary repeat stream. Intermediate and
final lengths are checked against the physical witness allowance.
[Macro codec](../demo/literal_macros.py) · [Copy codec](../demo/local_copy.py)

| Self-contained encoding of the same program and key | Encoded B | Expanded B |
| --- | ---: | ---: |
| Static repeats | 387 | 4,135 |
| Local literal macros around static repeats | 326 | 4,135 |
| Prior-byte copies around static repeats | 330 | 4,135 |

The 61-byte macro saving is about 15 virtual bytes per spend. Each
encoding commits different leaf bytes and needs its own signature.
The comparison's signing mode verifies a fresh signature and executes
each encoding using its own provisional leaf version. This experiment
establishes the cost for these two encoders. On the fixed public key,
the smallest encoding that expands to ordinary Script is 326 bytes. A separate
register leaf reaches 199 bytes by naming values directly and
executing bounded loops over registers. It needs its own interpreter.
[Register program, signed spend and work bounds](register-leaf-experiment.md)

```sh
python3 -m unittest discover -s bip-pq-suite/demo -p 'test_*.py'
python3 bip-pq-suite/demo/compare_fips205.py
python3 bip-pq-suite/demo/compare_compression.py --sign
```

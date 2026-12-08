# RegScript Lean model

This is an initial proof kernel for RegScript programs. It models named
registers, the forward witness stream, `READ`, SHA-256 `HASH`, `VERIFY_EQUAL`, and a
shared-state conditional branch at the decoded-instruction level. The
`Ensures` predicate states a property of **any** program in this subset;
`ensures_seq` composes proofs, and `verify_literal_prefix` proves a guard
property without requiring a template constructor. `literalTemplate_sound`
is an example of a generated program with a checked witness prefix.
`hashlockTemplate_accepts` proves that every successful spend has a
witness whose truncated SHA-256 digest matches the template parameter. The
truncation width is the parameter's byte length, from 1 to 32. Its proof
quantifies over all digest values and all hash implementations; no concrete
hash is baked into the theorem. `hashlock32bit_sound` explicitly states the
four-byte case.
`ensures_ifExact` composes independently proved properties of both arms of
an arbitrary conditional script. `ifExact_rejects_nonboolean` rules out
condition encodings that RegScript does not allow.
`keyHashTemplate_accepts` is the public key hash parameter case: for every
chosen HASH160 value, every accepted witness has that hash. The statement
also holds when callers restrict the parameter to 20 bytes; the model
has not yet proved the concrete HASH160 implementation returns 20 bytes.
`Encoding.lean` proves an exact fixed-register wire template is recognized
only in its intended 20-byte-digest shape. The reference Python VM accepts
that encoding with a matching 32-byte key and rejects a changed key.
`keyHashSignatureTemplate_sound` adds a signature check: for any chosen
public key hash, key, signature, and transaction digest, success implies
both a matching HASH160 and a true Schnorr verification result. The
cryptographic verifier and transaction digest remain abstract inputs.
`keyHashSignatureTemplate_complete` proves the matching key and signature
do satisfy the template in the modeled VM, with no leftover witness data.
The signed template explicitly selects secp256k1; RegScript defaults to
P-521. `Encoding.lean` recognizes its fixed 44-byte wire form. The Python
reference VM accepted a matching BIP340 signature and rejected a changed
signature for that exact form.
`runKeyHashSignatureWire_sound` and `runKeyHashSignatureWire_complete` are
the end-to-end safety and satisfaction theorems for this one modeled wire
language. They cover every 20-byte hash parameter and every 32-byte key
and 64-byte signature, subject to the abstract cryptographic predicates.
`runKeyHashSignatureWitness_sound` and its converse use the actual one-item
stream shape, with the key and signature split at byte 32. The transaction
digest remains an explicit input to this model.

Run `lake build` here to check all proofs. There are no `sorry` axioms.

The model is not yet a consensus model. In particular, it does not decode
wire bytes, authenticate P2MR commitments, scan for `SUCCESS`, account for
work, or implement the other RegScript instructions. The branch instruction
uses the proposal's exact condition values but does not yet model nested
body byte lengths or scan depth limits.
The modeled SHA-256 operation currently hashes one register, while the
proposal's `HASH` accepts vectors and a truncation width. Cryptographic
primitives are explicit parameters and have not been refined to concrete
SHA-256, HASH160, or BIP340 implementations. `SIGHASH` currently reads an
abstract transaction digest; its hash-type validity and transaction binding
still require a separate model and proof.
The fixed-template parser is not a general scanner or a refinement proof
from serialized VM execution to the Lean model. No consensus-wide security
conclusion about serialized scripts follows until those rules are connected
to this model and tested against the reference interpreter.

The next useful step is a byte decoder with a proved framing correspondence
to the reference vectors. After that, add instruction families and state
invariants in small groups. Miniscript-like claims can then be expressed as
program predicates: guaranteed resource bounds, authorization guards,
witness completeness, and explicit satisfaction conditions. A proof assistant
can check proofs for arbitrary scripts; an LLM can propose those proofs, but
Lean must verify them against a faithful semantics.

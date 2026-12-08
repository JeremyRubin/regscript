# Proving RegScript spending policies in Lean 4

A RegScript program is a list of bytes. Write a spending condition as a Lean
proposition, quantify over the program parameters and witness streams, and
prove that the general validator accepts exactly the spends described by the
condition. A literal inside a template can stay a variable throughout the
proof.

## Build and try a symbolic proof

Run `lake build` in this directory with the pinned Lean toolchain. The library
uses Lean's standard distribution. In a Lean file, import `RegScript`. For
example, this proves the policy for **every four-byte commitment**. The witness
is 32 bytes and the hash comparison uses the first four bytes of SHA-256.

```lean
import RegScript
open RegScript

example (ctx : VM.Context) (h : Vector UInt8 4) (funds : Bytes → Nat) :
    Proof.Implements {ctx with sha256 := Hash.sha256}
      (VM.hashlock 32 4 h.toArray.toList) funds
      (fun w => w.length = 32 ∧ 8 ≤ funds w ∧
        (Hash.sha256 w).take 4 = h.toArray.toList) := by
  simpa [VM.blocks] using VM.hashlock32_implements ctx 32 h funds
```

Here `Implements` quantifies over all streams, including empty, short, and
overlong ones. Instantiating `h` with a particular digest specializes the
same proof. The equality describes precisely the commitment that a four-byte
hash enforces. [Interactive walkthrough](https://jeremyrubin.github.io/regscript/proving-safety.html) ·
[Checked example](RegScript/SafetyDemo.lean) · [Hashlock proof](RegScript/Hashlock.lean)

## Prove a property of your own bytes

1. Define the byte string, optionally as a function of symbolic parameters.
   State an acceptance equivalence for an exact spending policy, or a one-way
   implication for a necessary condition.
2. Use `Proof.leafVC_iff` to replace a claim about execution with verification
   conditions. Reduce `Wire.scan` on the bytes. For a template, prove the
   scan result once for every allowed parameter, including values containing
   reserved opcode bytes.
3. Reduce the obligations for each instruction. Use `codeVC_append` for a
   sequence and `repeat_invariant` for a body with a symbolic iteration
   number. The conditions distinguish rejection, marker success and normal
   exit with a specific remaining work balance.
4. For a claim about spending an actual output, use `Host.checkInput` and
   `Proof.inputVC_iff`. These include P2MR authentication, witness framing,
   physical witness size and the transaction signature message.

A seven-byte program that reads and checks each loop ordinal has a short
proof over arbitrary streams and budgets. The signed key-hash example uses
the same rules for an entire transaction input.
[Raw loop proof](RegScript/OrdinalExample.lean) ·
[Verification conditions](RegScript/Proof.lean) ·
[Signed input proof](RegScript/HostSigned.lean)

## What the theorems establish

| Theorem | Claim |
| --- | --- |
| `Proof.inputVC_iff` | For every register witness, transaction, and predicate on the result, the verification conditions are equivalent to that predicate on validation. |
| `Host.signedInput_accepts_iff` | For any 20-byte key hash on its authenticated positive-depth path within the witness limit, acceptance is equivalent to an exact 96-byte stream, a matching HASH160, and a valid secp256k1 signature on the derived transaction digest. |
| `Host.signedInput_iff` | Every such successful spend consumes exactly 91 work units. |
| `Wallet.alternative_signed` | At fixed transaction context, two distinct satisfying streams reveal either different keys with the same HASH160 or two distinct valid signatures for the same key and message. |
| `Wallet.signed_nonMalleable` | The signed stream is unique among the streams a third party can supply, under the theorem's explicit key and signature availability hypotheses. |
| `Bounds.accepted_dispatches` | The program bytes give an upper bound on the instruction count of every accepted execution. The interpreter also charges operand-dependent work during execution. |

## Validation boundary

The semantics target the published register leaf and both of its curve
instructions at revision `a597adfb`. A scalar `SIGSITE` selects a site by
value. `SIGSITE here` selects the expanded instruction index, and
`SIGSITE here rN` also saves it as four big-endian bytes for later reuse.
The transaction entry point takes a decoded spending transaction with the
spent output for each input. It checks
one register input. The surrounding node supplies those UTXOs and enforces
transaction and block validity, including finality. Authenticated depth-zero
success and a positive-depth `SUCCESS` marker are explicit outcomes, so a
wallet theorem can account for both ways a spend may skip its program.
[Register Script](../register-script.md) · [Curve instructions](../register-curves.md)

Lean checks these proofs against the executable semantics in this package.
Correspondence with the proposal and its independent interpreters is checked
with conformance vectors. A universal equivalence proof against the Python or
C implementation is outside that evidence. Hash and signature verification
are concrete functions in `Host.checkInput`. Computational security
assumptions such as resistance to finding second preimages belong in the
protocol claim that uses them.

## Reproduce the checks

```sh
lake build
python3 check_curve_receipts.py
python3 check_spends.py
```

The default build checks the proofs, scanner boundaries, opcode results,
hash vectors, signature hash modes, and transaction acceptance tests. The
Python commands use this repository's published fixtures to replay signed
programs in Lean and compare their results and work with the reference.
The Pages build replays the signed spends, including signing at two loop
indices and saving and restoring a signature site.

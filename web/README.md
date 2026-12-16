# Proposal website and WebAssembly playground

The homepage introduces Register Script's post-quantum signature
framework and links to two signed paths for the same output. The
playground also has a three-instruction hashlock you can edit.
Resources collects the verifier proof, the signed key-hash walkthrough,
the transaction introspection guide and the language comparison.
[Browse resources](https://jeremyrubin.github.io/regscript/posts/index.html)
The build renders the specifications from the suite's Markdown and exports
the signed examples from its reference vectors. All site assets use relative
URLs, including the worker and the WebAssembly module.

## Build and preview

Run these commands from the proposal directory, the one containing
`register-script.md`, `interpreter/` and `web/`. The build uses Python
3.10 or newer, Node.js 20 or newer, Ruby with Kramdown, Clang with the wasm32
target, and `wasm-ld`. On Ubuntu, the compiler packages are `clang` and `lld`.
On macOS with Homebrew, install `llvm` and `lld`. Set `WASM_CC` to select
a specific Clang installation. Install the SimplicityHL 0.10.0 compiler on
your PATH as `simc`, or set `SIMC` to its executable path. The build uses
its Bitcoin target to measure the encoded examples.
[Compiler downloads](https://github.com/BlockstreamResearch/SimplicityHL/releases/tag/simplicityhl-0.10.0)

```sh
gem install --user-install --no-document kramdown -v 2.5.2
gem install --user-install --no-document kramdown-parser-gfm -v 1.1.0
python3 -B web/build.py
python3 -m http.server 8000 --bind 127.0.0.1 --directory build/pages
```

Open `http://127.0.0.1:8000/`. Serving the site over HTTP lets the
browser load the module worker and Wasm artifact. Rebuilding replaces the
generated contents of `build/pages/`.

## GitHub Pages deployment

The `Proposal site` workflow checks the Lean proofs and builds and tests
the site on pushes. The safety page displays and offers downloads of both
checked examples. [Signed key hash](../lean/RegScript/SignedSafetyDemo.lean) ·
[Hashlock](../lean/RegScript/SafetyDemo.lean)

A successful run on the default branch deploys its artifact to GitHub
Pages. The site uses **GitHub Actions** as its publishing source.
[Live site](https://jeremyrubin.github.io/regscript/) ·
[Deployment history](https://github.com/JeremyRubin/regscript/actions/workflows/pages.yml)

## Using the editor

Choose an example to see the program and replay its witness. Each
rendered draft links to its examples. The structural scan examples use
the exact bytes from the Register Script BIP, including malformed
encodings. The delegation example checks the signed two-input
transaction and shows each step of the authorization scan. It also
replays the draft's witness mutations and scope cases.
The current examples use the declared-bank leaf. The two-signature routine
pops a committed public key from the front of a two-slot bank on each call. The debugger shows each executed instruction at its
byte offset in the authenticated table.
The Lightning examples follow a signed HTLC from its commitment output
through the timeout transaction and its delayed or revocation spend.
[Lightning spending paths](editor/lightning.md)

The introspection examples enforce a vault and advance a counter using
either a P2MR state leaf or an `OP_RETURN` caboose. The comparison covers
the full vault path and sizes the trigger and withdrawal for hypothetical
CTV and NOINPUT digests. [Vault and counter comparison](editor/introspection.md)

**GSR Equivalent** and **Simplicity Equivalent** open editable source for the
selected example. Switching examples or languages keeps each edit for the
current page session. **Reset translation** restores the selected listing.
**Copy** and **Save file** use the visible buffer.
The byte table measures the shipped example. Script and argument columns
show payload lengths. The full witness includes both, CompactSize framing,
the control block, any fixture annex and the Simplicity CMR where applicable.
Translations use the same sibling depth with a Taproot internal key.
Simplicity sizes use the unpruned compiler output with fixed-width values
for unused branches. The table excludes transaction base bytes and extra
padding a validation budget might require. Delegation sums both inputs.
Each comparison opens at the spending condition. Scroll up to read its helpers.

The build translates the published programs into GSR macro assembly and
Bitcoin-target SimplicityHL. In the GSR listings, `OP_MACRO name { ... }`
declares a length-prefixed body and `OP_CALLMACRO name` names its index in
declaration order. `N * [ ... ]` repeats instructions at assembly time.
Standalone Winternitz openings form one fixed-size witness field per batch.
The listings feed recovered chain tips into the public-key hash in wire order.
SimplicityHL uses `for_while` for the remaining hash rounds and
`array_fold` for the openings and Merkle siblings. The SLH-DSA examples
group the FORS trees and hypertree layers into two ordered proof arrays.
Each tree and layer has one verifier shared by every iteration.
The layered RING verifier decodes its challenge in base five and walks
44 ring edges with a single step, doubling the offset modulo 16,381.
Ordinary Schnorr spends
use `OP_CHECKSIG` with a 64-byte default-sighash signature.
Simplicity uses typed witness fields and its native transaction digest for
signatures. The signature-site examples bind the site to that digest.
The covenants inspect transaction fields through GSR's `OP_TX` and the
Bitcoin Simplicity jets. They retain the original fee, sequence, output
script templates and counter limit. The caboose counter also rebuilds
the parent TXID to authenticate its previous state. The wide-curve examples check an additional
witness field for the even affine nonce coordinate. The delegation listing
covers the published signed two-input case. Scan listings include the
original bytes and identify the instruction or scan rule that decides them.
To compile a saved Simplicity listing, use
`simc --target bitcoin example.simf` with SimplicityHL 0.10.0.

**RegScript** is editable. **ByteCode** shows the decoded program, the
bytes covered by the leaf commitment. The playground puts that raw program
in the witness. Use **Save file** to download either view. Expand
**Witness stream** to edit the bytes the program reads. **Run script** or
Ctrl/Command+Enter executes it in a
local worker. The results show acceptance, instruction dispatches, hash
work and ticks spent and remaining. For a declared-bank script, the
playground runs a single-input transaction. Its pool contains four ticks
per declared CU, or four times `164 + serialized witness bytes` when the
header uses the default. Assembly errors identify the source line.

To step through a spend, select **Debug script**. The highlighted line is
the next instruction. **Step** executes it and shows the witness cursor,
work budget, registers and declared banks. **Back** revisits the previous execution
boundary, including earlier iterations of the same source line. **Finish**
runs through to verification or failure. Register values expand to show
their full hex. Each bank shows its live count and up to its three newest
entries, starting at age zero. The debugger
replays the same C verifier in its worker when navigating, keeping memory
bounded as loops run. Changing the assembly, stream or transaction context
closes the session.

Use **Suggestions** or **Ctrl+Space** in the assembly editor to see
instruction forms and operands. Type a prefix, choose a match with the
arrow keys and press **Tab** to insert it. **Escape** dismisses suggestions.
The [SHA-256 hashlock](https://jeremyrubin.github.io/regscript/playground.html?example=hashlock)
is a three-instruction example to try first.

**Replay example transaction** checks the program against the original
spent output. You can edit the witness stream in this mode. If an assembly
edit changes the bytecode, the playground explains why replay stops before
execution and offers to switch to a **Local test transaction**. In that
mode the playground builds a one-input, one-output transaction whose spent
output commits to the edited program. Signatures and checks that depend on
the original transaction may fail. The SHA-256 hashlock gives a short
policy to modify without signing. The curve examples show the
registered secp256k1 and P-521 paths and the generic tariff when loading
explicit parameters. Finney-384 uses an explicit descriptor with no
registered ID. The adapter bundles a pinned Noble library for hashes and
registered curve arithmetic and implements the draft's Jacobian trace
for explicit domains.
[Assembly syntax](editor/reference.md) · [C interpreter](../interpreter/README.md)

## Reproduce the checks

With Node.js 20 or newer, run these after building.

```sh
node --test web/editor/*.test.mjs
node web/wasm/test.mjs build/pages/wasm
node web/equivalents/test.mjs build/pages
```

The fixture generator checks serialized witnesses, input digests and
work against the signed vectors. The seven policy witnesses come from
the draft's signed policy tests, which generate fresh keys on each run.
The Wasm tests compare the browser interpreter's counters with the
Python reference and check the published scan outcomes. They also
change signatures and commitments to check rejection and exercise all
seven sighash modes. The introspection checks replay the vault and both
counters and verify that the interpreter rejects early withdrawal, a
redirected recovery and forged state.

The browser supports the historical flat and routine leaves, whose hash
operations still require SHA-1 and RIPEMD-160. The current declared-bank
leaf uses SHA-256. The public-key and historical hash adapter is checked in as
`web/wasm/crypto.mjs` with its upstream license. To reproduce that
bundle after inspecting or updating the adapter, run `npm ci --ignore-scripts` and
`npm run bundle` in `web/wasm/crypto/`. A normal Pages build uses the
existing bundle and requires no npm packages.

For guides, articles and draft summaries, follow the [editorial manual](EDITORIAL.md).

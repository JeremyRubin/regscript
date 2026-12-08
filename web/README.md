# Proposal website and WebAssembly playground

The site includes an interactive P2MR proof diagram, a guide to all eleven
draft BIPs, and a browser editor for Register Script. The build renders the
specifications from the suite's Markdown and exports the signed examples
from its reference vectors. All site assets use relative URLs, including
the worker and the WebAssembly module.

## Build and preview

Run these commands from the proposal directory, the one containing
`register-script.md`, `interpreter/` and `web/`. The build uses Python
3.10 or newer, Ruby with Kramdown, Clang with the wasm32 target, and
`wasm-ld`. On Ubuntu, the compiler packages are `clang` and `lld`.
On macOS with Homebrew, install `llvm` and `lld`. Set `WASM_CC` to select
a specific Clang installation.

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

The `Proposal site` workflow builds and tests the site on pushes.
A successful run on the default branch deploys its artifact to GitHub
Pages. The site uses **GitHub Actions** as its publishing source.
[Live site](https://jeremyrubin.github.io/regscript/) ·
[Deployment history](https://github.com/JeremyRubin/regscript/actions/workflows/pages.yml)

## Using the editor

Select a signed example to disassemble its exact program and replay the
witness. **Assembly** is editable. **Bytecode** shows the exact hex that
the output commits to. Use **Save file** to download either view. Expand **Witness stream** to edit the bytes the
program reads. **Run script** or Ctrl/Command+Enter executes it in a
local worker. The results show acceptance, instruction dispatches, hash
work and the per-input budget. Assembly errors identify the source line.

To step through a spend, select **Debug script**. The highlighted line is
the next instruction. **Step** executes it and shows the witness cursor,
work budget, registers and stacks. **Back** revisits the previous execution
boundary, including earlier iterations of the same source line. **Finish**
runs through to verification or failure. Register values expand to show
their full hex. The stack previews start with the top value. The debugger
replays the same C verifier in its worker when navigating, keeping memory
bounded as loops run. Changing the assembly, stream or transaction context
closes the session.

Use **Suggestions** or **Ctrl+Space** in the assembly editor to see
instruction forms and operands. Type a prefix, choose a match with the
arrow keys and press **Tab** to insert it. **Escape** dismisses suggestions.
The [SHA-256 hashlock](https://jeremyrubin.github.io/regscript/playground.html?example=hashlock)
is a three-instruction example to try first.

**Signed example** authenticates the selected program and control block
against the fixture's spent output. Altering the program usually fails
that commitment check. **Local test output** builds a one-input,
one-output transaction that commits to the edited program. Its new
signature digest can require a new signature. The SHA-256 hashlock gives
a short policy to modify without signing. The browser host supports the
registered secp256k1 and P-521 Schnorr checks. Programs calling explicit
curve-domain validation receive a host-unavailable result. The public-key
verification and legacy hash callbacks use a bundled, version-locked
Noble library. The playground handles one
Register Script input at a time. The separate delegation draft describes
transaction-wide authorization between inputs.
[Assembly syntax](editor/reference.md) · [C interpreter](../interpreter/README.md)

## Reproduce the checks

With Node.js 20 or newer, run these after building.

```sh
node --test web/editor/*.test.mjs
node web/wasm/test.mjs build/pages/wasm
```

The fixture generator checks the serialized witnesses, input digests and
work against the signed vectors. The Wasm tests then compare the browser
interpreter's counters with the Python reference, change signatures and
commitments to check rejection, and exercise all seven sighash modes.

The public-key and legacy hash adapter is checked in as
`web/wasm/crypto.mjs` with its upstream license. To reproduce that
bundle after inspecting or updating the adapter, run `npm ci --ignore-scripts` and
`npm run bundle` in `web/wasm/crypto/`. A normal Pages build uses the
existing bundle and requires no npm packages.

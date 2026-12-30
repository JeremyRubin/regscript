# Proposal website and WebAssembly playground

Read the draft BIPs, follow a spending example, or edit a program and run
it in the browser. The build renders the draft Markdown and prepares the
playground examples from the repository’s test vectors.
[Draft BIPs](guide/index.html) · [Learn RegScript](../posts/index.md)

## Build and preview

Run these commands from the repository root, the directory that contains
`register-script.md`, `interpreter/`, and `web/`.

The build uses Python 3.14 with `compression.zstd`, Node.js 20 or newer, Ruby with Kramdown,
Clang with support for `wasm32`, and `wasm-ld`. The compiler packages are
`clang` and `lld` on Ubuntu and `llvm` and `lld` with Homebrew. Set `WASM_CC`
if you need to select a particular Clang executable. The size comparisons
use SimplicityHL 0.10.0. Put `simc` on your `PATH` or set `SIMC` to its path.
[Compiler downloads](https://github.com/BlockstreamResearch/SimplicityHL/releases/tag/simplicityhl-0.10.0)

Install the Ruby packages and KaTeX once. The guide renders TeX to native MathML at build time.

```sh
gem install --user-install --no-document kramdown -v 2.5.2
gem install --user-install --no-document kramdown-parser-gfm -v 1.1.0
npm ci --prefix web/guide --ignore-scripts
```

Build the site and serve the generated files.

```sh
python3 -B web/build.py
python3 -m http.server 8000 --bind 127.0.0.1 --directory build/pages
```

Open [the local preview](http://127.0.0.1:8000/). After changing Markdown,
HTML, or JavaScript, run `python3 -B web/build.py` again from the same
checkout and refresh the page. The server reads `build/pages/` on each
request, so it can keep running while you rebuild. If the page looks out
of date, check that the server is serving `build/pages/` from this checkout
and that the build finished successfully.

The site serves Latin variable fonts from Fontsource locally. The fonts
come from version 5.3.1 of `@fontsource-variable/geist`,
`@fontsource-variable/geist-mono` and `@fontsource-variable/bodoni-moda`
(the optical size files). [SIL Open Font License](fonts/OFL.txt)

## GitHub Pages deployment

The **Proposal site** workflow builds the site and tests the playground
and transport on each push. A feature branch can skip the expensive
verification jobs when its only changes from a successful default branch
build are README files, posts or the Lean trust notes. Draft Markdown
stays in scope because its tables supply test vectors. If the comparison
is unavailable, all checks run.

The historical proof job reuses a successful check of the same pinned
revision, workflow, toolchain and preprocessed sources. Run the workflow
manually to force a fresh historical check. Default branch pushes always
run release verification before GitHub Pages publishes the site.
[Live site](https://jeremyrubin.github.io/regscript/) ·
[Deployment history](https://github.com/JeremyRubin/regscript/actions/workflows/pages.yml) ·
[Proof walkthrough](proving-safety.html)

## Using the editor

Start with the SHA-256 hashlock. Expand **Witness stream**, change the
first byte from `62` to `63`, and select **Run script**. The program can
still read seven bytes, but the digest comparison fails.
[Run the hashlock](playground.html?example=hashlock) ·
[Follow the three instructions](editor/reference.md)

The playground builds the C verifier with `RS_EXTENSIONS` and uses the
experimental grammar for assembly, disassembly and scheduling.
[These instructions](editor/reference.md#experimental-instructions)
are reserved `SUCCESS` markers in the base verifier. Never rely on them
to restrict a spend under the base rules.

### Edit and run

Edit the program under **RegScript**. Choose **Suggestions** or press
**Ctrl+Space** to see instruction forms and operands. Use the arrow keys
to pick a suggestion, **Tab** to insert it, and **Escape** to close the
list. **Bytecode** shows the encoded program bytes. **Save file** downloads
the current view.

**Replay example transaction** keeps the original transaction and spent
output. You can change the witness stream. If you change the program bytes,
the original output’s commitment check fails before execution. Switch to
**Local test transaction** to try the edited program in a new transaction
with one input and one output. A signature on the original transaction
may fail in the new one.

Select **Run script** or press **Ctrl/Command+Enter**. The result shows
whether the spend passed, how many instructions ran, and how much hashing
and work it used. For a current RegScript program, each compute unit (CU)
adds four ticks. Each input defaults to 164 CU plus one CU per byte
of its serialized witness. Assembly errors identify the source line.
[Work accounting](../register-script.md#work-accounting)

### Debug a spend

Select **Debug script** to pause before the first instruction. **Step** runs
the highlighted instruction and shows the registers, memory regions, witness bytes
read, and remaining budget. **Back** revisits the previous step, which can
be another visit to the same line inside a loop. **Run 1/s** advances one
step per second until you select **Pause** or execution ends. **Finish** runs
the rest of the example immediately. Expand a register value to see all its
bytes. Each memory region shows its live count, the ages of any
[cursors](editor/reference.md#remember-an-age-with-a-cursor) declared on it
and up to its three newest entries.

The debugger replays the C verifier to revisit a step. Changing the program,
witness, or transaction closes the current debugging session.

### Choose an example

- **Two signatures.** A routine takes the oldest public key from a
  two-slot memory region and checks its signature. The debugger shows where each
  instruction appears in the committed bytecode.
- **Delegation.** Replay the signed two-input transaction. See which
  earlier input authorizes the later one, then try the altered witnesses.
- **Lightning.** Follow a payment that settles, times out, or uses the
  revocation key. [Lightning spending paths](editor/lightning.md)
- **Vault and counters.** See how a program can check where a withdrawal
  goes, or insist that a counter increases when a coin moves.
  [Vault and counter comparison](editor/introspection.md)
- **Instruction scan.** See how the draft handles truncated instructions,
  malformed operands, and reserved success markers.
  [Scan rules](../register-script.md#scan-for-success)

### Compare programs

**GSR Equivalent** and **Simplicity Equivalent** show editable code for the
selected example. Edits persist while the page is open. **Reset translation**
restores the published version. **Copy** and **Save file** use the visible
code. Each view opens at the spending condition. Scroll up to see the
functions or macros it calls.

The size table measures the built-in example. The full witness counts the
program, arguments, item counts and lengths, control block, and any annex.
All three languages use P2MR control blocks at the same Merkle depth.
The Simplicity layout includes its 32-byte commitment root (CMR) and the
compiler’s fields for unused branches. Delegation totals cover both inputs. All figures count witness
bytes before any extra padding to pay for execution.

The compact Zstd columns show the size of each program after compression,
including the one-byte selector, decoded length and any page schedule.
A dash indicates a raw fallback or an inapplicable format. The comparison
counts a raw fallback as zero bytes saved. The build compresses each input’s serialized GSR script or compiled
Simplicity program. These are hypothetical transport sizes for GSR and
Simplicity.

The [witness size comparison](size-comparison.html) shows raw and compact Zstd
full witness sizes, with separate lines for the program, framing, and
witness data. Framing counts item-count and length prefixes. Each
language ranks by its smaller witness. The page counts first, second,
and third places and how often compact Zstd saves witness bytes.
The tutorials, conformance vectors, and delegation fixture are available
under **All examples** as unranked rows. The explicit secp256k1 vector
tests loading a curve descriptor from the program and reports RegScript
sizes only. The registered-ID secp256k1 example remains ranked.

The Recursive Stwo group uses the pinned study measurements. The batched
verifier counts once in the rankings, and the plain-call control is
available alongside it under the same group. Simplicity has no measured
Stwo witness. For GSR the 139,129-byte pinned program yields a 15,271-byte
compact item, including three schedule bytes. This projects the compression
size without checking GSR execution reads.
[Stwo study and replay](../studies/stark/zstd16/README.md#packed-stwo-replay)

In GSR, `OP_MACRO` stores a body once and `OP_CALLMACRO` calls it by index.
`N * [ ... ]` repeats code at assembly time. SimplicityHL uses `for_while`
for hash rounds and `array_fold` when processing chain openings or Merkle
siblings. To compile a saved listing with SimplicityHL 0.10.0, run
`simc --target bitcoin example.simf`.
[Great Script Restoration comparison](../posts/regscript-vs-gsr.md) ·
[Simplicity comparison](../posts/regscript-vs-simplicity.md)

## Reproduce the checks

After building, run these commands from the repository root.

```sh
node --test web/editor/*.test.mjs
node web/wasm/test.mjs build/pages/wasm
node web/equivalents/test.mjs build/pages
```

The build checks witness bytes, transaction digests, and work counts
against the signed test vectors. The browser tests compare the C
interpreter’s results with the Python reference. They replay signed
spends, try changes that should fail, and check all seven signature-hash
modes. The vault and counter tests check that early withdrawals,
redirected recoveries, and forged counter values fail.

The browser uses the checked-in `web/wasm/crypto.mjs` bundle for public-key
checks and the SHA-1 and RIPEMD-160 instructions in historical leaves. The
current leaf uses SHA-256 for hash instructions. See the adapter notes for
rebuild commands and details about curve selection.
[Browser cryptography](wasm/crypto/README.md)

For guides, articles, and draft summaries, use the
[editorial manual](EDITORIAL.md).

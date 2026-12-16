# Browser cryptographic callbacks

The browser verifier asks this module to check Schnorr signatures for
registered and explicit curves. The historical flat and routine leaves
also ask it for SHA-1 and RIPEMD-160. The WebAssembly interpreter runs
SHA-256 itself for RegScript instructions and P2MR transaction hashing.

For registered curves, the adapter uses point operations from
`@noble/curves` and digests from `@noble/hashes`. It checks the scalar
bounds, finds the point with the given public x-coordinate and even
y-coordinate, builds the tagged challenge, and checks the nonce point.
The build reads the registered parameters from the Python reference’s
table.

Explicit curves use the draft’s Jacobian formulas and multiplication
order. Those rules also define the result for composite moduli. C charges
the explicit-curve price for every load and signature check on one of
these domains. [Explicit verifier](explicit.mjs)

The two MIT-licensed packages are pinned by version
and integrity hash in the lockfile. Their license is embedded in the
generated module. [Adapter](browser.mjs) · [Curve draft](../../../register-curves.md)

GitHub Pages serves the checked-in `web/wasm/crypto.mjs`. To regenerate
it after changing the adapter or upgrading a library, run these commands in this directory.

```sh
npm ci --ignore-scripts
npm run bundle
```

The ordinary Pages build and browser tests use the local bundle. The
WebAssembly tests replay signed curve examples, cover explicit composite moduli and check the legacy
hash instructions against known answers. [Runtime tests](../test.mjs)

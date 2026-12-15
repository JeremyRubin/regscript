# Browser cryptographic callbacks

The WebAssembly host delegates public Schnorr verification for registered
and explicit curves to this module. The historical flat and routine leaves
also use its SHA-1 and RIPEMD-160 callbacks. SHA-256 for RegScript
instructions and P2MR transaction hashing runs inside WebAssembly.

The adapter uses the prime-field and point operations in `@noble/curves`
and the digest functions in `@noble/hashes`. It checks the draft's scalar
bounds, lifts the public x coordinate to the even point, constructs the
width-dependent tagged challenge, and checks the resulting nonce point.
The rebuild reads the registered domains from the same table as the
Python reference. Explicit descriptors use the draft's Jacobian formulas
and joint multiplication order, which also define verification for
composite moduli. The C VM charges the explicit tariff for every such
load and signature check. [Explicit verifier](explicit.mjs)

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

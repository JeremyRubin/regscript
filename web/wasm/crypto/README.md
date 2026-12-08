# Browser cryptographic callbacks

The WebAssembly host delegates SHA-1, RIPEMD-160, and public Schnorr
verification on secp256k1 and P-521 to this module. SHA-256 for Register
Script instructions and P2MR transaction hashing runs inside WebAssembly.

The adapter uses the prime-field and point operations in `@noble/curves`
and the digest functions in `@noble/hashes`. It checks the draft's scalar
bounds, lifts the public x coordinate to the even point, constructs the
width-dependent tagged challenge, and checks the resulting nonce point.
The rebuild reads the registered domains from the same table as the
Python reference. The two MIT-licensed packages are pinned by version
and integrity hash in the lockfile. Their license is embedded in the
generated module. [Adapter](browser.mjs) · [Curve draft](../../../register-curves.md)

GitHub Pages serves the checked-in `web/wasm/crypto.mjs`. To regenerate
it after changing the adapter or upgrading a library, run these commands in this directory.

```sh
npm ci --ignore-scripts
npm run bundle
```

The ordinary Pages build and browser tests use the local bundle. The
WebAssembly tests replay both registered-curve spends and check the legacy
hash instructions against known answers. [Runtime tests](../test.mjs)

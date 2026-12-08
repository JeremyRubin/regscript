// Rebuild from web/wasm/crypto with npm ci && npm run bundle.
import {execFileSync} from "node:child_process";
import {readFileSync} from "node:fs";
import {build} from "esbuild-wasm";

const table = execFileSync("python3", ["-B", "-c", `
import json, sys
sys.path.insert(0, "../../../demo")
from curves.curve_registry import NAMED_DOMAINS
print(json.dumps([[hex(getattr(curve, field)) for field in ("p", "a", "b", "gx", "gy", "n")]
                  for curve in NAMED_DOMAINS.values()]))
`], {encoding: "utf8"}).trim();

const license = readFileSync("node_modules/@noble/curves/LICENSE", "utf8");
if (license !== readFileSync("node_modules/@noble/hashes/LICENSE", "utf8"))
  throw new Error("The two upstream license notices differ; include both in the bundle.");
await build({
  entryPoints: ["browser.mjs"], outfile: "../crypto.mjs", bundle: true,
  format: "esm", platform: "browser", target: "es2020", minify: true,
  define: {REGISTERED_DOMAINS: table}, legalComments: "none",
  banner: {js: "/* Generated from crypto/browser.mjs. Includes @noble/curves and @noble/hashes.\n" + license + "\n*/"},
});

// Usage: node web/equivalents/test.mjs DIRECTORY_WITH_BUILT_SITE
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {join} from "node:path";

const directory = join(process.argv[2], "equivalents");
const loops = [
  ["fips", [14, 7, 35, 9]],
  ["shrincs-stateless", [10, 5]],
  ["ring", [44]],
  ["yukon-graph", [12]],
];

for (const [example, lengths] of loops) {
  const [gsr, sim] = await Promise.all(["gsr", "simf"].map(ext => readFile(join(directory, example + "." + ext), "utf8")));
  for (const n of lengths) {
    assert.match(gsr, new RegExp(String.raw`\b${n} \* \[ OP_CALLMACRO \w+ \]`), example + " GSR loop of " + n);
    assert.match(sim, new RegExp(String.raw`array_fold::<\w+, ${n}>\(`), example + " SimplicityHL fold of " + n);
  }
}
console.log("Verified reusable GSR and SimplicityHL loops in the hash proof listings.");

const catalog = JSON.parse(await readFile(join(process.argv[2], "wasm/examples.json"), "utf8"));
for (const {id, sizes} of catalog) {
  assert.equal(sizes.length, 3, id);
  for (const {script, arguments:args, witness} of sizes) {
    assert.ok(Number.isSafeInteger(script) && script > 0, id);
    assert.ok(Number.isSafeInteger(args) && args >= 0, id);
    assert.ok(Number.isSafeInteger(witness) && witness > script + args, id);
  }
}
// Seven argument bytes, a 43-byte RegScript program or 38-byte GSR
// program, and control blocks of 33 (P2MR) and 65 (Taproot) bytes.
const hashlock = catalog.find(entry => entry.id === "hashlock").sizes;
assert.deepEqual(hashlock.slice(0, 2), [
  {script:43, arguments:7, witness:87},
  {script:38, arguments:7, witness:114},
]);
assert.equal(hashlock[2].arguments, 7);

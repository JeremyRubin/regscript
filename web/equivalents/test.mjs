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

// Usage: node web/equivalents/test.mjs DIRECTORY_WITH_BUILT_SITE
import assert from "node:assert/strict";
import {access, readFile} from "node:fs/promises";
import {join} from "node:path";
import {witnessPlacements} from "../witness-sizes.mjs";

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
const unranked = new Set(["Getting started", "Structural scan vectors", "Delegation", "Curve conformance"]);
const framed = bytes => bytes + (bytes < 253 ? 1 : bytes <= 0xffff ? 3 : 5);
for (const {id, group, comparisonEligible, regscriptOnly, sizes} of catalog) {
  assert.equal(comparisonEligible, !unranked.has(group), id);
  assert.equal(sizes.length, 3, id);
  const [reg, gsr, sim] = sizes;
  const inputs = id === "delegation" ? 2 : 1;
  if (id === "secp256k1-explicit") {
    assert.equal(comparisonEligible, false);
    assert.equal(regscriptOnly, true);
    assert.equal(group, "Curve conformance");
    assert.deepEqual([gsr, sim], [null, null]);
    for (const ext of ["gsr", "simf"]) {
      await assert.rejects(access(join(directory, id + "." + ext)), {code: "ENOENT"});
    }
  } else {
    assert.equal(gsr.witnessData - gsr.arguments, reg.witnessData - reg.arguments, id);
    assert.equal(sim.witnessData - sim.arguments, reg.witnessData - reg.arguments + 32 * inputs, id);
  }
  for (const [index, size] of sizes.entries()) {
    if (!size) continue;
    const {script, taggedProgram, arguments:args, witness, taggedWitness,
           framing, taggedFraming, witnessData} = size;
    assert.ok(Number.isSafeInteger(script) && script > 0, id);
    assert.ok(Number.isSafeInteger(args) && args >= 0, id);
    assert.ok(Number.isSafeInteger(witness) && witness > script + args, id);
    assert.ok(Number.isSafeInteger(framing) && framing > 0 && witnessData >= args, id);
    assert.equal(witness, script + framing + witnessData, id);
    if (id === "delegation" && index === 0) continue;
    assert.ok(Number.isSafeInteger(taggedProgram) && taggedProgram > 0, id);
    // The GSR and Simplicity delegation rows reveal the same program twice.
    assert.equal(taggedWitness, witness + inputs * (framed(taggedProgram / inputs) - framed(script / inputs)), id);
    assert.equal(taggedWitness, taggedProgram + taggedFraming + witnessData, id);
  }
}
// Seven argument bytes, a 43-byte RegScript program or 38-byte GSR
// program, with the same 33-byte P2MR control block.
const hashlock = catalog.find(entry => entry.id === "hashlock").sizes;
assert.deepEqual(hashlock.slice(0, 2).map(({script, arguments:args, witness}) => ({script, arguments:args, witness})), [
  {script:43, arguments:7, witness:87},
  {script:38, arguments:7, witness:82},
]);
assert.equal(hashlock[2].arguments, 7);
assert.deepEqual(witnessPlacements(hashlock), [
  {bytes: 87, place: 2}, {bytes: 82, place: 1}, {bytes: 209, place: 3},
]);
assert.deepEqual(witnessPlacements(catalog.find(({id}) => id === "feature-tour").sizes), [
  {bytes: 584, place: 2}, {bytes: 497, place: 1}, {bytes: 1154, place: 3},
]);
assert.deepEqual(witnessPlacements([{witness: 16}, {witness: 20, taggedWitness: 16}, {witness: 17}]), [
  {bytes: 16, place: 1}, {bytes: 16, place: 1}, {bytes: 17, place: 3},
]);

const benchmarks = JSON.parse(await readFile(join(directory, "benchmarks.json"), "utf8"));
assert.deepEqual(benchmarks.map(({comparisonEligible, sizes}) => [
  comparisonEligible,
  sizes.map(size => size && [size.witness, size.taggedWitness]),
  witnessPlacements(sizes).map(placement => placement?.place ?? null),
]), [
  [true, [[332242, 230774], [364201, 240393], null], [1, 2, null]],
  [false, [[449415, 243809], [364201, 240393], null], [2, 1, null]],
]);
assert.deepEqual(benchmarks[0].sizes.slice(0, 2).map(({framing, taggedFraming, witnessData}) => [
  framing, taggedFraming, witnessData,
]), [[12, 10, 224897], [175, 173, 224897]]);

const fips = catalog.find(entry => entry.id === "fips").sizes;
assert.deepEqual(fips.slice(1).map(({script, taggedProgram}) => [script, taggedProgram]), [
  [2597, 717],  // GSR, including its macro definitions and calls.
  [5107, 4512], // Compiled Simplicity program.
]);

for (const [id, raw, tagged, witness, taggedWitness] of [
  ["fips", 197, 217, 8220, 8240],
  ["fips-embedded", 287, 255, 8184, 8152],
  ["fips-reconstructed", 227, 252, 8122, 8147],
]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  assert.deepEqual([reg.script, reg.taggedProgram, reg.witness, reg.taggedWitness],
    [raw, tagged, witness, taggedWitness], id);
}

for (const [id, raw, tagged, argumentsBytes] of [
  ["lightning-htlc-success", 93, 133, 96],
  ["lightning-htlc-timeout", 101, 143, 128],
]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  assert.deepEqual([reg.script, reg.taggedProgram, reg.arguments], [raw, tagged, argumentsBytes], id);
}

for (const [id, bytes, argumentsBytes] of [
  ["introspection-vault-trigger", 636, 200],
  ["introspection-vault-withdraw", 295, 104],
  ["introspection-vault-recover", 298, 104],
  ["introspection-matt-counter", 418, 73],
  ["introspection-caboose-counter", 335, 112],
]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  assert.deepEqual([Math.min(reg.witness, reg.taggedWitness), reg.arguments], [bytes, argumentsBytes], id);
}

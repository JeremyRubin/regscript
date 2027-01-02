// Usage: node web/equivalents/test.mjs DIRECTORY_WITH_BUILT_SITE
import assert from "node:assert/strict";
import {access, readFile} from "node:fs/promises";
import {join} from "node:path";
import {witnessPlacements} from "../witness-sizes.mjs";

const directory = join(process.argv[2], "equivalents");
const loops = [
  ["fips", [14, 7, 35, 9]],
  ["shrincs-stateful", [32]],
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
const unranked = new Set(["Getting started", "ZSTD-P2", "Embedded programs", "Structural scan vectors", "Delegation", "Curve conformance"]);
const framed = bytes => bytes + (bytes < 253 ? 1 : bytes <= 0xffff ? 3 : 5);
for (const {id, group, comparisonEligible, regscriptOnly, sizes} of catalog) {
  assert.equal(comparisonEligible, !unranked.has(group), id);
  assert.equal(sizes.length, 3, id);
  const [reg, gsr, sim] = sizes;
  const inputs = id === "delegation" ? 2 : 1;
  if (id === "secp256k1-explicit" || id === "unroll" || id === "timed-hashlock" || id === "fee-limit" ||
      group === "ZSTD-P2" || group === "Embedded programs" ||
      (group === "Structural scan vectors" && regscriptOnly)) {
    assert.equal(comparisonEligible, false);
    assert.equal(regscriptOnly, true);
    if (id === "secp256k1-explicit") assert.equal(group, "Curve conformance");
    assert.deepEqual([gsr, sim], [null, null]);
    for (const ext of ["gsr", "simf"]) {
      await assert.rejects(access(join(directory, id + "." + ext)), {code: "ENOENT"});
    }
  } else {
    assert.equal(gsr.witnessData - gsr.arguments, reg.witnessData - reg.arguments, id);
    assert.equal(sim.witnessData - sim.arguments, reg.witnessData - reg.arguments + 32 * inputs, id);
  }
  for (const size of sizes) {
    if (!size) continue;
    const {script, taggedProgram, arguments:args, witness, taggedWitness,
           framing, taggedFraming, witnessData} = size;
    assert.ok(Number.isSafeInteger(script) && script > 0, id);
    assert.ok(Number.isSafeInteger(args) && args >= 0, id);
    assert.ok(Number.isSafeInteger(witness) && witness > script + args, id);
    assert.ok(Number.isSafeInteger(framing) && framing > 0 && witnessData >= args, id);
    assert.equal(witness, script + framing + witnessData, id);
    if (taggedProgram === undefined) {
      assert.equal(taggedWitness, undefined, id);
      assert.equal(taggedFraming, undefined, id);
      continue;
    }
    assert.ok(Number.isSafeInteger(taggedProgram) && taggedProgram > 0, id);
    // The GSR and Simplicity delegation rows reveal the same program twice.
    assert.equal(taggedWitness, witness + inputs * (framed(taggedProgram / inputs) - framed(script / inputs)), id);
    assert.equal(taggedWitness, taggedProgram + taggedFraming + witnessData, id);
  }
}
// Seven argument bytes, a 40-byte RegScript program or 38-byte GSR
// program, with the same 33-byte P2MR control block.
const hashlock = catalog.find(entry => entry.id === "hashlock").sizes;
assert.deepEqual(hashlock.slice(0, 2).map(({script, arguments:args, witness}) => ({script, arguments:args, witness})), [
  {script:40, arguments:7, witness:84},
  {script:38, arguments:7, witness:82},
]);
assert.equal(hashlock[2].arguments, 7);
assert.deepEqual(witnessPlacements(hashlock), [
  {bytes: 84, place: 2}, {bytes: 82, place: 1}, {bytes: 209, place: 3},
]);
assert.deepEqual(witnessPlacements(catalog.find(({id}) => id === "feature-tour").sizes), [
  {bytes: 944, place: 2}, {bytes: 401, place: 1}, {bytes: 1118, place: 3},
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
  [true, [[330667, 230752], [364201, 240341], null], [1, 2, null]],
  [false, [[413128, 242568], [364201, 240341], null], [2, 1, null]],
]);
assert.deepEqual(benchmarks[0].sizes.slice(0, 2).map(({framing, taggedFraming, witnessData}) => [
  framing, taggedFraming, witnessData,
]), [[12, 10, 224897], [175, 173, 224897]]);

const fips = catalog.find(entry => entry.id === "fips").sizes;

// The static summaries and the interactive table describe the same signed spends.
const pageText = async path => (await readFile(join(process.argv[2], path), "utf8"))
  .replace(/<[^>]*>/g, " ").replace(/\s+/g, " ");
const [home, guide, proof, comparison] = await Promise.all(
  ["index.html", "guide/index.html", "proving-safety.html", "size-comparison.html"].map(pageText));
const grouped = n => n.toLocaleString("en-US");
assert.ok(home.includes(`${fips[0].script} B`));
assert.ok(home.includes(`${grouped(fips[0].witness)}-byte witness`));
assert.ok(guide.includes(`${fips[0].script}-byte program`));
assert.ok(proof.includes(`${fips[0].script}-byte verifier`));
for (const id of ["hybrid-wots", "hybrid-fips", "shrincs-stateful", "shrincs-stateless"]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  if (id.startsWith("hybrid-")) assert.ok(home.includes(`${grouped(reg.witness)} B witness`), id);
  assert.ok(guide.includes(`${grouped(reg.witness)}-byte`), id);
}
for (const [id, label] of [["fips", "SLH-DSA-SHA2-128s"], ["wots-04", "Winternitz 0x04"], ["wots-08", "Winternitz 0x08"]]) {
  const [reg, gsr, sim] = witnessPlacements(catalog.find(entry => entry.id === id).sizes);
  const row = `${label} ${grouped(reg.bytes)} B [0-9,]+ B ${grouped(gsr.bytes)} B ${grouped(sim.bytes)} B`;
  assert.match(comparison, new RegExp(row), id);
}

assert.deepEqual(fips.slice(1).map(({script, taggedProgram}) => [script, taggedProgram]), [
  [2812, 747],  // GSR, including its macro definitions and calls.
  [5028, 4484], // Compiled Simplicity program.
]);

for (const [id, raw, tagged, witness, taggedWitness] of [
  ["fips", 157, undefined, 8052, undefined],
  ["fips-embedded", 263, 214, 8160, 8109],
  ["fips-reconstructed", 201, undefined, 8096, undefined],
  ["shrincs-stateful", 181, undefined, 879, undefined],
  ["shrincs-stateless", 183, undefined, 5998, undefined],
]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  assert.deepEqual([reg.script, reg.taggedProgram, reg.witness, reg.taggedWitness],
    [raw, tagged, witness, taggedWitness], id);
}

for (const [id, raw, tagged, argumentsBytes] of [
  ["lightning-htlc-success", 84, undefined, 96],
  ["lightning-htlc-timeout", 90, undefined, 128],
]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  assert.deepEqual([reg.script, reg.taggedProgram, reg.arguments], [raw, tagged, argumentsBytes], id);
}

const readme = await pageText("guide/text/README.html");
// The README separates the signature from the other witness arguments.
for (const id of ["fips", "shrincs-stateful", "shrincs-stateless", "wct", "wct-radix64", "ring",
                  "wct-fast", "wct-cold", "wct5", "yukon-fors", "yukon-graph", "compact-slh", "wots", "wots-0e"]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  const selected = reg.taggedWitness ?? reg.witness;
  assert.match(readme, new RegExp(` ${reg.script} [0-9,]+ ${grouped(reg.witness)} ${grouped(selected)} `),
    id + " README program and witness sizes");
}
const notes = await pageText("guide/text/web/editor/introspection-notes.html");
for (const [id, label, bytes, argumentsBytes] of [
  ["introspection-vault-trigger", "Vault trigger", 478, 200],
  ["introspection-vault-withdraw", "Delayed withdrawal", 244, 104],
  ["introspection-vault-recover", "Vault recovery", 247, 104],
  ["introspection-matt-counter", "Counter with P2MR state leaf", 276, 73],
  ["introspection-caboose-counter", "Counter with OP_RETURN caboose", 276, 112],
]) {
  const [reg] = catalog.find(entry => entry.id === id).sizes;
  assert.deepEqual([Math.min(reg.witness, reg.taggedWitness ?? reg.witness), reg.arguments], [bytes, argumentsBytes], id);
  const {context, expected} = JSON.parse(await readFile(join(process.argv[2], "wasm", id + ".json"), "utf8"));
  // Version, counts, one empty-scriptSig input, serialized outputs and locktime.
  const base = 4 + 1 + 41 + 1 + context.outputHex.length / 2 + 4;
  const weight = 4 * base + 2 + reg.witness;
  const raw = `${reg.script} + ${reg.witness - reg.script} = ${reg.witness}`;
  assert.ok(readme.includes(raw), id + " README witness");
  assert.ok(notes.includes(`${label} ${raw} ${weight} / ${Math.ceil(weight / 4)} ${expected.dispatches} ${expected.spent}`),
    id + " raw cost row");
  const item = bytes < reg.witness ? reg.taggedProgram : reg.script;
  assert.ok(notes.includes(`${label} ${reg.script} ${item} ${bytes}`), id + " selected witness row");
}

for (const {sizes: [reg]} of benchmarks) {
  assert.ok(readme.includes(`${grouped(reg.taggedProgram)}-byte`), "Stwo program item");
  assert.ok(readme.includes(grouped(reg.taggedWitness)), "Stwo witness");
}
const [batched, gsr] = benchmarks[0].sizes;
assert.ok(comparison.includes(grouped(gsr.taggedProgram - batched.taggedProgram)), "Stwo program savings");
assert.ok(comparison.includes(grouped(batched.taggedWitness)), "Stwo witness comparison");

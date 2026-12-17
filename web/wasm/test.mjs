// Usage: node web/wasm/test.mjs DIRECTORY_WITH_WASM_AND_FIXTURES
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFile} from "node:fs/promises";
import {join} from "node:path";
import {verifyDelegation, mutations} from "../delegation.mjs";
import {assemble, disassemble, instructionNames, flatOnlyInstructions, sighashNames} from "../editor/assembly.mjs";
import {parseAssembly} from "../editor/syntax.mjs";
import {createRunner} from "./runtime.mjs";

const directory = process.argv[2];
const wasmBytes = await readFile(join(directory, "register.wasm"));
const {instance: abi} = await WebAssembly.instantiate(wasmBytes, {
  crypto: {legacy_hash() {}, registered_schnorr() {}, explicit_domain() {}, explicit_schnorr() {}},
});
assert.equal(abi.exports.play_run.length, 4, "existing browser callers use the four-argument verifier");
const runner = await createRunner({wasmBytes});
const hex = (value) => Uint8Array.from(Buffer.from(value, "hex"));
const readFixture = async name => JSON.parse(await readFile(join(directory, name + ".json"), "utf8"));
const examples = await readFixture("examples");

assert.equal(examples[0].id, "feature-tour");
const tour = await readFixture(examples[0].id);
const tourCode = parseAssembly(tour.assembly, true);
const covered = new Set(tourCode.map(({op, args}) => op === "TIMELOCK" ? op + " " + args[0] : op));
for (const name of instructionNames.filter(name => !flatOnlyInstructions.includes(name)))
  assert.ok(covered.has(name), "feature tour covers " + name);
assert.deepEqual(new Set(tourCode.filter(x => x.op === "SIGHASH").map(x => x.args[1])), new Set(sighashNames));

const hashlock = await readFixture("hashlock");
assert.ok(runner.run({program: assemble(hashlock.assembly, hashlock.leafVersion), stream: hex(hashlock.streamHex)}).ok,
  "the published playground hashlock accepts its witness");

const signed = examples.filter(example => example.kind === "signed");
for (const {id: name} of signed) {
  const fixture = await readFixture(name);
  const program = hex(fixture.programHex);
  if (name === "fips" || name === "fips-funded")
    assert.ok(program.length < 200, name + " exceeds 199 script bytes");
  const leafVersion = parseInt(fixture.context.controlHex.slice(0, 2), 16) & 0xfe;
  assert.equal(leafVersion, 0xda, name + " spends the declared-bank leaf");
  assert.deepEqual(assemble(fixture.assembly ?? disassemble(program, leafVersion), leafVersion), program, name + " assembly round-trip");
  const stream = hex(fixture.streamHex);
  const execute = (updates = {}) => runner.run({program, stream, context: fixture.context, ...updates});
  const result = execute();
  assert.ok(result.ok, JSON.stringify(result));
  for (const field of ["witnessBytes", "spent", "remaining", "dispatches", "hashCalls", "hashBlocks"])
    assert.equal(result[field], fixture.expected[field], name + " " + field);
  assert.equal(result.successMarker, false);
  const finished = runner.debug({program, stream, context: fixture.context}, "end");
  assert.equal(finished.state, "accepted");
  assert.equal(finished.phase, "exit");
  assert.equal(finished.step, result.dispatches);
  if (name === "feature-tour") {
    assert.equal(finished.registers[2], fixture.expected.sighashHex);
    assert.equal(finished.registers[10], fixture.expected.ancestorSighashHex);
  }
  for (const field of ["spent", "remaining", "dispatches", "hashCalls", "hashBlocks", "witnessBytes"])
    assert.equal(finished[field], result[field]);
  const forged = runner.debug({program: hex("f0"), stream, context: fixture.context}, 0);
  assert.equal(forged.phase, "entry");
  assert.equal(forged.state, "rejected");
  assert.deepEqual(forged.registers, []);
  assert.equal(forged.offset, null);
  assert.equal(execute({program: hex("f0")}).ok, false, "authenticate before success scan");
  const changedSequence = (fixture.context.sequence ^ 1) >>> 0;
  assert.equal(execute({context: {...fixture.context, sequence: changedSequence}}).ok, false, name + " sighash binds tx");
  if (name === "signed-key-hash-depth-zero") {
    assert.equal(fixture.context.controlHex, "db");
    assert.equal(execute({stream: stream.slice(0, 32)}).ok, false, "the single leaf requires its signature");
  }
  if (name === "p521" || name === "secp256k1") {
    const invalidScalar = stream.slice();
    invalidScalar.fill(0xff, invalidScalar.length / 2);
    assert.equal(execute({stream: invalidScalar}).ok, false, name + " scalar range");
  }
  if (name === "signature-sites") {
    const reused = stream.slice();
    reused.copyWithin(64, 0, 64);
    assert.equal(execute({stream: reused}).ok, false, "the first site cannot authorize the second");
  }
  if (name === "signature-site-restore") {
    const saved = runner.debug({program, stream, context: fixture.context}, 3);
    assert.equal(saved.state, "paused");
    assert.equal(saved.registers[1], "00000002", "SIGSITE saved its current index as four bytes");
  }
  stream[stream.length - 1] ^= 1;
  assert.equal(execute().ok, false, name + " corrupt signature");
}

const scan = examples.filter(example => example.kind === "scan");
for (const {id} of scan) {
  const {programHex, streamHex, expectedState, leafVersion} = await readFixture(id);
  const program = hex(programHex);
  let source;
  try { source = disassemble(program, leafVersion); }
  catch { source = "RAW 0x" + programHex + ";"; }
  assert.deepEqual(assemble(source, leafVersion), program, id + " assembly round-trip");
  const input = {program, stream:hex(streamHex), leafVersion};
  const result = runner.run(input);
  const state = !result.ok ? "rejected" : result.successMarker ? "reserved" : "accepted";
  assert.equal(state, expectedState, id);
  assert.equal(runner.debug(input, "end").state, expectedState, id + " debugger");
}

const lightningNames = ["htlc-success", "htlc-timeout", "htlc-revocation", "delayed-sweep", "timeout-penalty"];
const [success, timeout, revocation, delayed, penalty] =
  await Promise.all(lightningNames.map(name => readFixture("lightning-" + name)));

// The first-stage leaves open the same outpoint and the two second-stage
// leaves open output zero of the timeout transaction.
for (const {context} of [success, revocation]) {
  assert.equal(context.outpointHex, timeout.context.outpointHex);
  assert.equal(context.spentScriptHex, timeout.context.spentScriptHex);
}
const little32 = n => {
  const bytes = Buffer.alloc(4);
  bytes.writeUInt32LE(n);
  return bytes;
};
const hash = data => createHash("sha256").update(data).digest();
const tagged = (tag, ...parts) => {
  const prefix = hash(tag);
  return hash(Buffer.concat([prefix, prefix, ...parts]));
};

// Leaf A selects its parent. B selects the same node two edges up.
// A third executable leaf sits outside that subtree at the same output.
{
  const branch = (a, b) => tagged("TapBranch", ...[a, b].sort(Buffer.compare));
  const program = (depth, dst) => assemble(`MAIN {
    SIGHASH_ANCESTOR_DEPTH_N ${dst} ${depth}; READ r1 32; VERIFY_EQUAL r1 ${dst};
  }`);
  const a = program(1, "r0"), b = program(2, "r2"), outside = program(1, "r3");
  const leaf = code => tagged("TapLeaf", Uint8Array.of(0xda, code.length), code);
  const spare = Buffer.alloc(32);
  const pair = branch(leaf(b), spare);
  const ancestor = branch(leaf(a), pair);
  const root = branch(ancestor, leaf(outside));
  const context = {...delayed.context, spentScriptHex: "5220" + root.toString("hex"), annexHex: "50abcd"};
  const amount = Buffer.alloc(8);
  amount.writeBigUInt64LE(BigInt(context.inputAmount));
  const message = (scope, spentScriptHex) => tagged("RegScript/AncestorSighash",
    hex("0000"), little32(context.version), little32(context.lockTime),
    hash(hex(context.outpointHex)), hash(amount), hash(hex("22" + spentScriptHex)),
    hash(little32(context.sequence)), hash(hex(context.outputHex)), hex("03"), little32(0),
    hash(hex("03" + context.annexHex)), scope, hex("00ffffffff"));
  const digest = message(ancestor, context.spentScriptHex);
  const spend = (code, path, overrides = {}) => runner.run({program: code, stream: digest,
    context: {...context, controlHex: "db" + Buffer.concat(path).toString("hex"), ...overrides}});
  assert.equal(spend(a, [pair, leaf(outside)]).ok, true);
  assert.equal(spend(b, [spare, leaf(a), leaf(outside)]).ok, true);
  assert.equal(spend(outside, [ancestor]).ok, false);
  assert.equal(spend(a, [pair, leaf(outside)], {annexHex: "50abcc"}).ok, false);
  assert.equal(spend(b, [leaf(a), spare, leaf(outside)]).ok, false);

  // Replay all 4,096 sibling bytes, then request the first parent again.
  const code = assemble("MAIN { SIGHASH_ANCESTOR_DEPTH_N r0 128; SIGHASH_ANCESTOR_DEPTH_N r1 1; }");
  const path = Array.from({length: 128}, (_, i) => hash(little32(i)));
  const fullRoot = path.reduce(branch, leaf(code));
  const spentScriptHex = "5220" + fullRoot.toString("hex");
  const full = runner.debug({program: code, stream: hex(""), context: {...context, spentScriptHex,
    controlHex: "db" + Buffer.concat(path).toString("hex")}}, "end");
  assert.equal(full.state, "accepted");
  assert.equal(full.spent, 1 + 2 + 25 * 2 + 3 * 129);
  assert.equal(full.registers[0], message(fullRoot, spentScriptHex).toString("hex"));
  assert.equal(full.registers[1], message(branch(leaf(code), path[0]), spentScriptHex).toString("hex"));
}

// One routine consumes a LE32 witness, returns its eight-byte word and
// compares it to the literal at its second instruction.
const routine = hex("0100010db02ac0ff08000000000000010202");
const routineRoot = tagged("TapLeaf", Uint8Array.of(0xf6, routine.length), routine);
const routineInput = {program: routine, stream: hex("02010000"),
  context: {...delayed.context, controlHex: "f7", spentScriptHex: "5220" + routineRoot.toString("hex")}};
assert.ok(runner.run(routineInput).ok);
assert.ok(runner.run({...routineInput, context: undefined, leafVersion: 0xf6}).ok);
assert.equal(runner.debug(routineInput, 1).offset, 6);
assert.equal(runner.debug(routineInput, "end").state, "accepted");
assert.equal(runner.run({...routineInput, stream: hex("02000000")}).ok, false);
assert.equal(runner.run({...routineInput, context: {...routineInput.context, controlHex: "e9"}}).ok, false);

const unused = hex("01000002b02a");
const unusedRoot = tagged("TapLeaf", Uint8Array.of(0xf6, unused.length), unused);
const idleRoutine = runner.run({program: unused, stream: hex(""),
  context: {...delayed.context, controlHex: "f7", spentScriptHex: "5220" + unusedRoot.toString("hex")}});
assert.ok(idleRoutine.ok);
assert.equal(idleRoutine.dispatches, 0);
assert.equal(idleRoutine.successMarker, false);

// Replay the complete program in the draft through the default leaf entry.
const wrapped = hex("0101020102b050b01511b03f00b01512b03f00b01513b03f00b180c1ff0102");
const deque = {program: wrapped, stream: hex("")};
const receipt = runner.run(deque);
assert.ok(receipt.ok);
assert.equal(receipt.dispatches, 11);
assert.equal(receipt.spent, 25);
assert.equal(receipt.successMarker, false);
const after = runner.debug(deque, "end");
assert.deepEqual(after.banks, [{count: 1, newest: ["03"]}]);
assert.equal(after.registers[1], "02");
assert.equal(runner.debug({...deque, stream: hex("01")}, "end").reason, "Program ended with unread witness bytes.");
assert.equal(runner.run({program: hex("0000"), stream: hex("")}).successMarker, false);
assert.equal(runner.run({program: hex("0000f0"), stream: hex("")}).successMarker, true);

const arrays = {program: assemble("BANK b0 1:1; ARRAY b1 var2:2; ARRAY b2 2:3; MAIN { CONST r0 0xcafe; BWRITE b2 1 r0; }"), stream: hex("")};
assert.deepEqual(runner.debug(arrays, 0).banks, [
  {count: 0, newest: []}, {count: 2, newest: ["", ""]}, {count: 3, newest: ["0000", "0000", "0000"]},
]);
assert.deepEqual(runner.debug(arrays, "end").banks[2], {count: 3, newest: ["0000", "cafe", "0000"]});

const batched = assemble("ROUTINE f0 { CONST r1 0x; } MAIN { BATCH(0..=1, f0:1) { INVOKE f0 0x78; } }", 0xda);
const batchInput = {program: batched, stream: hex("")};
const batchReceipt = runner.run(batchInput);
assert.ok(batchReceipt.ok);
assert.equal(batchReceipt.dispatches, 5);
assert.equal(batchReceipt.spent, 11 + Math.ceil(batched.length / 8));
const secondCall = runner.debug(batchInput, 3);
assert.equal(secondCall.ordinal, 1);
assert.equal(secondCall.registers[0], "78");

// At input index zero, SINGLE still hashes output zero when a caboose is appended.
const scopes = assemble("SIGHASH r0 DEFAULT; SIGHASH r1 SINGLE;", 0xe8);
const leaf = tagged("TapLeaf", Uint8Array.of(0xe8, scopes.length), scopes);
const sibling = Buffer.alloc(32);
const scopesContext = {...delayed.context, controlHex: "e9" + sibling.toString("hex"),
  spentScriptHex: "5220" + tagged("TapBranch", sibling, leaf).toString("hex")};
const scopesInput = {program: scopes, stream: hex(""), context: scopesContext};
const oneOutput = runner.debug(scopesInput, "end");
const twoOutputs = runner.debug({...scopesInput, context: {
  ...scopesContext, outputHex: scopesContext.outputHex + "0000000000000000016a",
}}, "end");
assert.equal(oneOutput.state, "accepted");
assert.equal(twoOutputs.state, "accepted");
assert.notEqual(oneOutput.registers[0], twoOutputs.registers[0]);
assert.equal(oneOutput.registers[1], twoOutputs.registers[1]);
assert.throws(() => runner.run({...scopesInput, context: {
  ...scopesContext, outputHex: scopesContext.outputHex + "0000000000000000026a",
}}), /canonically serialized TxOuts/);

const tx = timeout.context;
const stripped = Buffer.concat([
  little32(tx.version), Buffer.from([1]), hex(tx.outpointHex), Buffer.from([0]), little32(tx.sequence),
  Buffer.from([1]), hex(tx.outputHex), little32(tx.lockTime),
]);
const secondStageOutpoint = hash(hash(stripped)).toString("hex") + "00000000";
for (const {context} of [delayed, penalty]) {
  assert.equal(context.outpointHex, secondStageOutpoint);
  assert.equal(context.spentScriptHex, tx.outputHex.slice(18));
  assert.equal(context.inputAmount, Buffer.from(tx.outputHex, "hex").readBigUInt64LE().toString());
}

function lightningInput(fixture) {
  return {program:hex(fixture.programHex), stream:hex(fixture.streamHex), context:{...fixture.context}};
}
function failedAt(input, opcode) {
  const result = runner.debug(input, "end");
  assert.equal(result.state, "rejected");
  assert.equal(result.phase, "execute");
  const bytes = hex(opcode);
  assert.deepEqual(input.program.slice(result.offset, result.offset + bytes.length), bytes);
}
const wrongPreimage = lightningInput(success);
wrongPreimage.stream[0] ^= 1;
failedAt(wrongPreimage, "c0ff"); // VERIFY_EQUAL with an inline payment hash.
const missingSignature = lightningInput(timeout);
missingSignature.stream = missingSignature.stream.slice(0, 64);
failedAt(missingSignature, "0240"); // The second READ of a 64-byte signature.
const earlyTimeout = lightningInput(timeout);
earlyTimeout.context.lockTime--;
failedAt(earlyTimeout, "b011");
const earlySweep = lightningInput(delayed);
earlySweep.context.sequence--;
failedAt(earlySweep, "b012");

const introspection = new Map();
for (const {id} of examples.filter(example => example.kind === "introspection")) {
  const fixture = await readFixture(id);
  const input = {program: hex(fixture.programHex), stream: hex(fixture.streamHex), context: fixture.context};
  assert.deepEqual(assemble(fixture.assembly, 0xda), input.program, id + " published assembly");
  const result = runner.run(input);
  assert.ok(result.ok && !result.successMarker, id);
  for (const field of ["witnessBytes", "spent", "remaining", "dispatches", "hashCalls", "hashBlocks"])
    assert.equal(result[field], fixture.expected[field], id + " " + field);
  introspection.set(id, input);
}

const trigger = introspection.get("introspection-vault-trigger");
const withdraw = introspection.get("introspection-vault-withdraw");
const recover = introspection.get("introspection-vault-recover");
const triggerTx = trigger.context;
const pendingOutpoint = hash(hash(Buffer.concat([
  little32(triggerTx.version), hex("01" + triggerTx.outpointHex + "00"), little32(triggerTx.sequence),
  hex("01" + triggerTx.outputHex), little32(triggerTx.lockTime),
]))).toString("hex") + "00000000";
for (const {context} of [withdraw, recover]) {
  assert.equal(context.outpointHex, pendingOutpoint);
  assert.equal(context.spentScriptHex, triggerTx.outputHex.slice(18));
}
assert.equal(triggerTx.controlHex, withdraw.context.controlHex, "the recovery leaf survives the trigger");
failedAt({...withdraw, context: {...withdraw.context, sequence: withdraw.context.sequence - 1}}, "b012");

const wrongSignature = trigger.stream.slice();
wrongSignature[wrongSignature.length - 1] ^= 1;
failedAt({...trigger, stream: wrongSignature}, "b0130a");
const redirected = recover.context.outputHex.slice(0, -2) + "00";
failedAt({...recover, context: {...recover.context, outputHex: redirected}}, "ce0d");

for (const id of ["matt", "caboose"]) {
  const counter = introspection.get(`introspection-${id}-counter`);
  const forgedState = counter.stream.slice();
  forgedState[forgedState.length - 1]++;
  failedAt({...counter, stream: forgedState}, "ce0d");
}
const caboose = introspection.get("introspection-caboose-counter");
const wrongOutput = caboose.context.outputHex.slice(0, -2) + "2b";
failedAt({...caboose, context: {...caboose.context, outputHex: wrongOutput}}, "ce0d");

const delegation = await readFixture("delegation");
const authorized = verifyDelegation(delegation, "signed");
assert.equal(authorized.ok, true, authorized.reason);
assert.deepEqual(authorized.steps.map(({i, pending}) => [i, pending]), [[1, 1], [0, 0]]);
for (const id of mutations.keys()) assert.equal(verifyDelegation(delegation, id).ok, false, id);
for (const [i, sample] of delegation.scopeCases.entries())
  assert.equal(verifyDelegation(delegation, i).ok, sample.valid, sample.notation);

function local(program, stream = "") {
  return runner.run({program: hex(program), stream: hex(stream), leafVersion: 0xe8});
}

assert.equal(local("").ok, true);
assert.equal(local("").successMarker, false);
assert.equal(local("f0").successMarker, true);
assert.equal(local("0001", "ab").ok, true);
assert.equal(local("0001", "").ok, false);
assert.equal(local("", "ab").ok, false);
// These headers invoke hash callbacks in the flat leaf and are SUCCESS
// markers in the declared-bank leaf.
for (const [kind, expected] of [
  [0x0d, "a9993e364706816aba3e25717850c26c9cd0d89d"],
  [0x0c, "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"],
  [0x0f, "bb1be98c142444d7a56aa3981c3942a978e4dc33"],
]) {
  const program = "0003b1" + kind.toString(16).padStart(2, "0") + "00c1ff14" + expected;
  assert.ok(local(program, "616263").ok);
  const result = runner.run({program: hex("0000" + program), stream: hex("616263"), leafVersion: 0xda});
  assert.ok(result.ok && result.successMarker);
}
const doubleHash = "00000003b10e00c1ff20" + hash(hash(Buffer.from("abc"))).toString("hex");
assert.ok(runner.run({program: hex(doubleHash), stream: hex("616263"), leafVersion: 0xda}).ok);
// The explicit-domain schedule is defined even over a composite modulus.
const ringDomain = "b023010f0001000107";  // p=15, a=0, b=1, G=(0,1), n=7
const ringCheck = "00020120b224100001b01302";
assert.ok(local(ringDomain + ringCheck, "0001" + "00".repeat(32)).ok);
assert.equal(local(ringDomain + ringCheck, "0002" + "00".repeat(32)).ok, false);
for (const descriptor of [
  "010f0001000207",             // Generator off the curve.
  "01100001000107",             // Even modulus.
  "02000f00000001000000010007", // Modulus width is nonminimal.
  "010f0001000101",             // Order is too small.
]) assert.equal(local("b023" + descriptor).ok, false, descriptor);
const zeroMessage = "00".repeat(32);
for (const signature of ["0f01", "0007"])
  assert.equal(local(ringDomain + ringCheck, signature + zeroMessage).ok, false);
assert.equal(local("b02301110202000613" + ringCheck, "0001" + zeroMessage).ok, false,
             "p = 1 mod 4 is accepted by LOADCURVE but fails the Schnorr lift");

// Independent Python SighashContext.digest answers for this program. SIGSITE
// sets site zero. READ checks the digest against the witness stream.
const sighashes = [
  [0, "f4d57d5404866bb2e5b4304aca2c9881c189ffa2c476fa144b536499723ce4af"],
  [1, "d6714fc9df6d47b60abc2b1b9ad6a96eb7d503c25a5ce4ca5ae0b4e352a477d6"],
  [2, "77a78c42d331f27a0c325c272be2f573abeb1e867ebeb3cc97c2ef2313238a95"],
  [3, "6a4803ad8cb78509b157b3f26dc2b634a1a0c1bb275bd3198b78f5355fc20faf"],
  [0x81, "2bc1b408be0bfcfd76d607cb5bc8b127d954fa8816419f065101a4a2b7986eb2"],
  [0x82, "c0e5ab93bbabc4e6e8956ffe0f7dc633dd0292be477aff2261229b9ccbb256bf"],
  [0x83, "7c1d84a8ff190b883f0af4f23bab45d385d402d5675abef7486cad6c2a965945"],
];
for (const [flag, digest] of sighashes) {
  const code = Uint8Array.of(0xb0, 0x1b, 0x10, 0xd0, flag, 0x01, 0x20, 0xc0, 0x01);
  assert.ok(runner.run({program: code, stream: hex(digest), leafVersion: 0xe8}).ok);
}
console.log(`WASM matched the reference for ${signed.length} signed spends and ${scan.length} scan vectors.`);
console.log(`WASM matched ${introspection.size} transaction introspection spends and rejected the altered vault and counter spends.`);
console.log(`Delegation verified the signed transaction, ${mutations.size} mutations and ${delegation.scopeCases.length} scope cases.`);

// Each step is a boundary in actual execution. Repeated loop body visits
// have the same byte offset but distinct ordinals, stream positions and data.
function debug(program, stream, step) {
  return runner.debug({program: hex(program), stream: hex(stream), leafVersion: 0xe8}, step);
}
const loop = "5001020f01b01911b00000b01a";
const start = debug(loop, "abcd", 0);
assert.equal(start.state, "paused");
assert.equal(start.offset, 0);
assert.equal(start.previousOffset, null);
assert.equal(start.spent, 0);
assert.deepEqual(start.registers, Array(15).fill(""));
const first = debug(loop, "abcd", 1);
assert.equal(first.offset, 3);
assert.equal(first.ordinal, 0);
const second = debug(loop, "abcd", 2);
assert.equal(second.offset, 3);
assert.equal(second.previousOffset, 3);
assert.equal(second.ordinal, 1);
assert.equal(second.streamOffset, 1);
assert.deepEqual(second.mainTop, ["ab"]);
const lastRead = debug(loop, "abcd", 3);
assert.deepEqual(lastRead.mainTop, ["cd", "ab"]);
assert.equal(lastRead.ordinal, null);
const moved = debug(loop, "abcd", 4);
assert.equal(moved.altDepth, 1);
assert.deepEqual(moved.altTop, ["01"]);
assert.deepEqual(debug(loop, "abcd", 2), second);
const unclean = debug(loop, "abcd", "end");
assert.equal(unclean.state, "rejected");
assert.equal(unclean.phase, "exit");
assert.equal(unclean.offset, null);
assert.equal(unclean.mainDepth, 2);
assert.match(unclean.reason, /main stack/);

const failedRead = debug("00010001", "ab", "end");
assert.equal(failedRead.state, "rejected");
assert.equal(failedRead.phase, "execute");
assert.equal(failedRead.step, 2);
assert.equal(failedRead.offset, 2);
assert.equal(failedRead.previousOffset, 0);
const beforeRead = debug("00010001", "ab", failedRead.step - 1);
assert.equal(beforeRead.state, "paused");
assert.equal(beforeRead.offset, failedRead.offset);
assert.equal(beforeRead.spent, failedRead.spent);
assert.equal(beforeRead.streamOffset, failedRead.streamOffset);
assert.equal(failedRead.registers[0], "ab");
assert.equal(debug("0001", "ab", 1).state, "accepted");
assert.equal(debug("0001", "ab", 1).previousOffset, 0);
assert.match(debug("", "ab", "end").reason, /unread witness/);

// An unchosen IF arm is structurally scanned; its ordinary instructions
// do not appear as executable steps. Reserved success still precedes execution.
const conditional = "b01420020200010001";
assert.equal(debug(conditional, "cd", 1).offset, 7);
assert.equal(debug(conditional, "cd", 2).registers[0], "cd");
const marker = debug("b014200100f0", "", 0);
assert.equal(marker.state, "reserved");
assert.equal(marker.phase, "scan");
assert.equal(marker.offset, 5);
assert.equal(marker.step, 0);
assert.deepEqual(marker.registers, []);
const malformed = debug("0001b0", "ab", 0);
assert.equal(malformed.phase, "scan");
assert.equal(malformed.state, "rejected");
assert.equal(malformed.offset, 2);
assert.equal(malformed.dispatches, 0);
assert.equal(debug("", "", 0).state, "accepted");
assert.equal(local("0001", "ab").ok, true);
console.log("WASM debug boundaries matched execution, control flow, final checks and failure state.");

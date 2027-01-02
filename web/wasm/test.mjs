// Usage: node web/wasm/test.mjs DIRECTORY_WITH_WASM_AND_FIXTURES
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFile} from "node:fs/promises";
import {join} from "node:path";
import {verifyDelegation, mutations} from "../delegation.mjs";
import {assemble, assembleWithMap, disassemble, instructionNames, reductionModes,
  sighashNames, sliceModes, stringNames, wordFormats, zeroSources} from "../editor/assembly.mjs";
import {parseAssembly} from "../editor/syntax.mjs";
import {createRunner} from "./runtime.mjs";

const directory = process.argv[2];
const wasmBytes = await readFile(join(directory, "register.wasm"));
const {instance: abi} = await WebAssembly.instantiate(wasmBytes, {
  crypto: {registered_schnorr() {}, explicit_domain() {}, explicit_schnorr() {}},
});
assert.equal(abi.exports.play_run.length, 4, "existing browser callers use the four-argument verifier");
const runner = await createRunner({wasmBytes});
const hex = (value) => Uint8Array.from(Buffer.from(value, "hex"));
const readFixture = async name => JSON.parse(await readFile(join(directory, name + ".json"), "utf8"));
const examples = await readFixture("examples");

assert.equal(examples[0].id, "feature-tour");

function checkFeatureTour(assembly, input, finished) {
  const {records:code} = parseAssembly(assembly);
  const operands = name => code.filter(s => s.op === name).map(s => s.args);
  const modes = (name, field) => new Set(operands(name).map(args => args[field]));
  const covered = new Set(code.map(({op, args}) =>
    op === "TIMELOCK" || (op === "PATH" && args[0] === "TAPBRANCH") ? op + " " + args[0] : op));
  for (const name of instructionNames) {
    // One transaction cannot use both height and timestamp lock units.
    if (name === "TIMELOCK ABS_TIME" || name === "TIMELOCK REL_TIME512")
      assert.ok(assembly.includes("# " + name + " "), "feature tour explains " + name);
    else assert.ok(covered.has(name), "feature tour covers " + name);
  }
  assert.deepEqual(modes("CALL", 1), new Set(["EXEC", "ARGS"]));
  assert.deepEqual(new Set(operands("CALL").map(args => args.at(-1))), new Set(["CLOBBER", "RESTORE"]));
  assert.deepEqual(modes("FILL", 0), new Set(["0", 'z""']));
  assert.deepEqual(modes("REDUCE", 0), new Set(reductionModes));
  assert.deepEqual(modes("SPECSTR", 1), new Set(stringNames));
  assert.deepEqual(modes("SLICE", 1), new Set(sliceModes));
  assert.deepEqual(modes("PACK", 2), new Set(wordFormats));
  assert.deepEqual(modes("UNPACK", 2), new Set(wordFormats));
  assert.deepEqual(modes("LOADCURVE", 0), new Set(["secp256k1", "P-521", "EXPLICIT"]));
  assert.deepEqual(new Set(operands("PATH").filter(args => args[0] !== "TAPBRANCH")
    .map(args => args[3].split(":")[0])), new Set(["leaf", "node"]));
  assert.deepEqual(modes("SHA256STREAM", 0), new Set(["UPDATE", "FINALIZE"]));
  const types = modes("SIGHASH", 1);
  for (const flag of sighashNames) assert.ok(types.has(flag), "feature tour covers SIGHASH " + flag);
  assert.ok([...types].some(flag => /^r\d+$/.test(flag)));
  assert.ok([...types].some(flag => flag.endsWith("|CODEPOSITION")));
  const tokens = new Set(code.flatMap(s => s.args));
  for (let n = 0; n <= 15; n++) assert.ok(tokens.has("b" + n), "feature tour uses b" + n);
  for (const value of zeroSources) assert.ok(tokens.has(value), "feature tour uses " + value);
  assert.ok(code.some(s => s.codeBlocks));
  assert.ok(operands("CONST").some(args => args[2] === "AS"));
  assert.ok(operands("SIZE").some(args => args[1] === "PROGRAM"));
  assert.ok(operands("SLICE").some(args => args[1] === "bytes[i]" && args[2] === "PROGRAM"));
  // The tour reconstructs its own TapLeaf. With no siblings this is the output root.
  assert.equal(input.context.spentScriptHex, "5220" + finished.registers[14]);

  // Trace actual dispatches so a skipped instruction cannot satisfy coverage.
  const {sourceAt} = assembleWithMap(assembly);
  const visited = new Set();
  for (let step = 0; step < finished.step; step++) {
    const point = runner.debug(input, step);
    visited.add(sourceAt(point.offset).from);
  }
  const structural = new Set(["BUDGET", "EMPTY", "FILL", "ROUTINE", "MAIN", "ELSE", "}"]);
  for (const {op, from, line} of code)
    if (!structural.has(op)) assert.ok(visited.has(from), `unvisited ${op} on tour line ${line}`);
}

const hashlock = await readFixture("hashlock");
assert.ok(runner.run({program: assemble(hashlock.assembly, hashlock.leafVersion), stream: hex(hashlock.streamHex)}).ok,
  "the published playground hashlock accepts its witness");

const unroll = await readFixture("unroll");
const expanded = assemble(unroll.assembly, unroll.leafVersion);
assert.ok(expanded.length > 128 * 1024, "the UNROLL! example crosses the resident program limit");
const compact = disassemble(expanded, unroll.leafVersion);
assert.match(compact, /UNROLL! r0 IN 1\.\.22000 STEP 2/);
assert.deepEqual(assemble(compact, unroll.leafVersion), expanded);
const sum = runner.debug({program: expanded, stream: hex(unroll.streamHex), leafVersion: unroll.leafVersion}, "end");
assert.equal(sum.state, "accepted");
assert.equal(sum.registers[1], "4050360700000000", "the first 11,000 odd numbers sum to 121,000,000");

function checkNamedAssembly(name, program, leafVersion) {
  const source = disassemble(program, leafVersion);
  assert.doesNotMatch(source, /\bRAW!/, name + " has a named instruction for every opcode");
  assert.deepEqual(assemble(source, leafVersion), program, name + " disassembly round-trip");
}

async function embeddedExample(name) {
  const {assembly, leafVersion, streamHex} = await readFixture(name);
  const program = assemble(assembly, leafVersion);
  checkNamedAssembly(name, program, leafVersion);
  const input = {program, leafVersion, stream: hex(streamHex)};
  const finished = runner.debug(input, "end");
  assert.equal(finished.state, "accepted", name);
  return {input, registers: finished.registers};
}

const dormant = await embeddedExample("deadcode");
const active = await embeddedExample("deadcode-active");
const successor = await embeddedExample("deadcode-switch");
const opaque = await embeddedExample("data-opaque");
assert.equal(dormant.input.program.length, active.input.program.length);
assert.deepEqual(dormant.input.program.slice(-5), active.input.program.slice(-5));
assert.equal(runner.run({...dormant.input, stream: active.input.stream}).ok, false, "bb remains unread");
assert.equal(runner.run({...active.input, stream: dormant.input.stream}).ok, false, "second read needs a byte");
assert.equal(runner.run({...active.input, stream: hex("aacc")}).ok, false, "second check requires bb");
assert.deepEqual(hex(successor.registers[5]), active.input.program, "JOIN constructs the active program");
assert.equal(opaque.registers[1], "f05211", "SLICE reads the reserved byte as data");

const scanned = await embeddedExample("deadcode-scanned");
const {assembly: branch} = await readFixture("deadcode-scanned");
const enabled = assemble(branch.replace('IF z""', 'IF b1'));
const expected = scanned.input.program.slice();
assert.equal(expected[7], 0x20);
expected[7] = 0x11;
assert.deepEqual(enabled, expected, "only the IF selector changes");
assert.deepEqual(enabled.slice(-5), active.input.program.slice(-5));
assert.equal(runner.run({...scanned.input, program: enabled}).ok, false);
assert.equal(runner.run({...active.input, program: enabled}).ok, true);

const signed = examples.filter(example => example.kind === "signed");
for (const {id: name} of signed) {
  const fixture = await readFixture(name);
  const program = hex(fixture.programHex);
  const leafVersion = parseInt(fixture.context.controlHex.slice(0, 2), 16) & 0xfe;
  assert.equal(leafVersion, 0xda, name + " spends the declared-bank leaf");
  checkNamedAssembly(name, program, leafVersion);
  if (fixture.assembly)
    assert.deepEqual(assemble(fixture.assembly, leafVersion), program, name + " published assembly");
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
  if (["fips", "fips-funded", "hybrid-fips"].includes(name)) {
    assert.equal(program.length, 157, name);
    assert.equal(stream.length, 7856, name + " reads only the standard signature");
    assert.equal(result.dispatches, 392, name);
    assert.equal(finished.banks[0].count, 0, name + " consumed all roots and digits");
  }
  if (name === "feature-tour") {
    checkFeatureTour(fixture.assembly, {program, stream, context: fixture.context}, finished);
    const initial = runner.debug({program, stream, context: fixture.context}, 0);
    assert.deepEqual(initial.cursors, [{bank: 2, age: 0}, {bank: 3, age: 0}]);
    assert.deepEqual(finished.cursors, [{bank: 2, age: 1}, {bank: 3, age: 1}]);
    assert.equal(finished.registers[13], "2ab103a0ffa02aa003a0ffa0");
    assert.deepEqual(initial.banks[1], {count: 2, newest: ["", ""]});
    assert.deepEqual(finished.banks[1], {count: 1, newest: [""]});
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
  if (name === "signature-sites" || name === "signature-labels") {
    const reused = stream.slice();
    reused.copyWithin(64, 0, 64);
    assert.equal(execute({stream: reused}).ok, false, name + " rejects a repeated first signature");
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
  catch { source = "RAW! 0x" + programHex + ";"; }
  if (expectedState === "accepted") assert.deepEqual(assemble(source, leafVersion), program, id);
  if (expectedState === "reserved") assert.throws(() => assemble(source, leafVersion), /SUCCESS/, id);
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

// Exercise the host field adapter on a real two-level control path. The
// second output follows a multi-byte CompactSize length in the first.
// Subtract its amount directly from the input, borrowing across bytes.
{
  const program = assemble(`FILL(0) u256 m0[129]; MAIN {
    TXGET r0 VERSION; TXGET r1 LOCKTIME;
    TXGET r2 INPUT_COUNT; TXGET r3 OUTPUT_COUNT;
    TXGET r4 INPUT_INDEX; TXGET r5 HAS_ANNEX;
    TXGET r6 INPUT_LEAFHASH b0; TXGET r7 INPUT_PREVOUT b0;
    TXGET r8 INPUT_SEQUENCE b0; TXGET r9 INPUT_AMOUNT b0;
    TXGET r10 INPUT_SCRIPT b0;
    TXGET r11 OUTPUT_AMOUNT b1; TXGET r12 OUTPUT_SCRIPT b1;
    TXGET r13 SPENDING_TOTAL; TXGET r14 TX_FEE;
    VERIFY_EQUAL r13 r9;
    SUB r13 r13 r14; VERIFY_EQUAL r13 u64le(233);
    SUB r13 r9 r11; VERIFY_EQUAL r13 u64le(99768);
    LOADPATH m0 b0; TRIM m0 b0 b0;
    PATH TAPBRANCH r13 r6 m0 b1;
    COUNT r14 m0; PATH TAPBRANCH r14 r13 m0 r14;
  }`);
  const leaf = tagged("TapLeaf", Uint8Array.of(0xda, program.length), program);
  const low = Buffer.alloc(32), high = Buffer.alloc(32, 255);
  const inner = tagged("TapBranch", low, leaf);
  const root = tagged("TapBranch", inner, high);
  const script = "51".repeat(520);
  const context = {...delayed.context, version:2, lockTime:0x12345678, sequence:0xfffffffd, annexHex:"5001",
    inputAmount:"100000", controlHex:"db" + low.toString("hex") + high.toString("hex"),
    spentScriptHex:"5220" + root.toString("hex"),
    outputHex:"0100000000000000fdfd00" + "51".repeat(253) + "e800000000000000fd0802" + script};
  const input = {program, stream:hex(""), context};
  assert.equal(runner.debug(input, 15).spent - runner.debug(input, 0).spent, 15,
               "all 15 fields cost one dispatch each, including the 520-byte script");
  const end = runner.debug(input, "end");
  assert.equal(end.state, "accepted");
  assert.deepEqual(end.registers, [
    "02000000", "78563412", "01000000", "02000000", "00000000", "01", leaf.toString("hex"),
    context.outpointHex, "fdffffff", "a086010000000000", context.spentScriptHex,
    "e800000000000000", script, inner.toString("hex"), root.toString("hex"),
  ]);
  assert.equal(end.banks[0].count, 0);
  const overspent = runner.run({program, stream:hex(""), context:{...context, inputAmount:"232"}});
  assert.match(overspent.reason, /host/);
  const missing = runner.run({program, stream:hex(""), context:{...context, outputHex:"010000000000000000"}});
  assert.equal(missing.ok, false);
  assert.throws(() => runner.run({program, stream:hex(""), context:{...context, outputHex:""}}), /Missing serialized/);
}

// The former result-tape and flat control headers are no longer spendable
// even when the output commits to the exact historical program.
for (const [leaf, programHex, streamHex] of [[0xf6, "0100010db02ac0ff08000000000000010202", "02010000"],
                                            [0xe8, "0001", "02"]]) {
  const program = hex(programHex);
  const root = tagged("TapLeaf", Uint8Array.of(leaf, program.length), program);
  const context = {...delayed.context, controlHex: (leaf | 1).toString(16), spentScriptHex: "5220" + root.toString("hex")};
  assert.equal(runner.run({program, stream: hex(streamHex), context}).ok, false);
  assert.throws(() => runner.run({program, stream: hex(streamHex), leafVersion: leaf}), /leaf version/);
}

// Replay the complete program in the draft through the default leaf entry.
const wrapped = assemble(`EMPTY u8 m0[2];
  ROUTINE f0() RETURNS () { WRITE m0 r0; }
  MAIN {
    MOVE r0 b1; CALL f0 EXEC CLOBBER;
    MOVE r0 b2; CALL f0 EXEC CLOBBER;
    MOVE r0 b3; CALL f0 EXEC CLOBBER;
    POPFRONT r1 m0; VERIFY_EQUAL r1 0x02;
  }`);
const deque = {program: wrapped, stream: hex("")};
const receipt = runner.run(deque);
assert.ok(receipt.ok);
assert.equal(receipt.dispatches, 11);
assert.equal(receipt.spent, 22);
assert.equal(receipt.successMarker, false);
const after = runner.debug(deque, "end");
assert.deepEqual(after.banks, [{count: 1, newest: ["03"]}]);
assert.equal(after.registers[1], "02");
assert.equal(runner.debug({...deque, stream: hex("01")}, "end").reason, "Program ended with unread witness bytes.");
assert.equal(runner.run({program: hex("00"), stream: hex("")}).successMarker, false);
assert.equal(runner.run({program: hex("00f0"), stream: hex("")}).successMarker, true);

const labeled = assemble(`MAIN {
  IF z"" { CONST r0 0x616263 AS @text; }
  SLICE BYTES r1 PROGRAM @text 3;
  VERIFY_EQUAL r1 0x616263;
}`);
const copied = runner.run({program: labeled, stream: hex("")});
assert.ok(copied.ok && !copied.successMarker);
assert.equal(copied.dispatches, 3);

const block = assemble(`MAIN {
  IF z"" { CODEBLOCK! @data { CONST r0 0x616263 AS @text; } }
  SLICE BYTES r1 PROGRAM @text;
  SLICE BYTES r2 PROGRAM @data[..2];
  VERIFY_EQUAL r1 0x616263;
  VERIFY_EQUAL r2 0x2003;
}`);
assert.deepEqual(assemble(disassemble(block)), block);
const blockResult = runner.run({program: block, stream: hex("")});
assert.ok(blockResult.ok && !blockResult.successMarker);
assert.equal(blockResult.dispatches, 5);

// The second digit selects a zero-round chain. It still consumes the second witness state.
{
  const program = assemble(`MAIN {
    CONST r0 0x0001;
    REPEAT(0..=1) { CHAIN push(m0) witness r0[i] 1 1:16 b1 i; }
    JOIN r1 pop(m0):2;
  }`);
  const stream = Buffer.from(Array.from({length:32}, (_, i) => i));
  const result = runner.debug({program, stream}, "end");
  const first = hash(Buffer.concat([Buffer.from([1, 0, 0]), stream.subarray(0, 16)]));
  assert.equal(result.state, "accepted");
  assert.equal(result.registers[1], Buffer.concat([first.subarray(0, 16), stream.subarray(16)]).toString("hex"));
  assert.equal(runner.run({program, stream:stream.subarray(0, 31)}).ok, false);
}

// Each popped value gets a length, including the empty element in the middle.
{
  const program = assemble(`MAIN {
    CONST push(m0) 0xaa;
    MOVE push(m0) z"";
    CONST r0 0xbbcc;
    JOIN r1 FRAMED m0[1] m0[0] r0;
    SHA256STREAM FINALIZE r3 16 IV FRAMED m0[1] m0[0] r0;
    SHA256STREAM UPDATE r2 IV FRAMED pop(m0):2;
    SHA256STREAM FINALIZE r2 16 r2 FRAMED r0;
  }`);
  const result = runner.debug({program, stream:hex("")}, "end");
  const fields = Buffer.from("0100000000000000aa00000000000000000200000000000000bbcc", "hex");
  assert.equal(result.state, "accepted");
  assert.equal(result.registers[1], fields.toString("hex"));
  assert.equal(result.registers[2], hash(fields).subarray(0, 16).toString("hex"));
  assert.equal(result.registers[3], result.registers[2]);
}

// A raw FINALIZE IV accepts a full vector even when it exceeds 1,024 bytes.
{
  const program = assemble(`BUDGET 500CU; MAIN {
    JOIN r0 z256 z256 z8;
    HASH r1 32${" r0".repeat(64)};
  }`);
  const result = runner.debug({program, stream:hex("")}, "end");
  assert.equal(result.state, "accepted");
  assert.equal(result.registers[1], hash(Buffer.alloc(520 * 64)).toString("hex"));
}

for (const name of stringNames) {
  if (name === "SHA256IV" || name.endsWith("Midstate")) {
    const data = Buffer.from(Array.from({length:65}, (_, i) => i));
    const expected = name === "SHA256IV" ? hash(data) : tagged(name.slice(0, -"Midstate".length), data);
    const program = assemble(`MAIN {
      SPECSTR r1 ${name};
      READ r2 62;
      READ push(m0) 2;
      READ r3 1;
      SHA256STREAM UPDATE r1 r1 r2;
      SHA256STREAM FINALIZE r1 32 r1 pop(m0):1 r3;
    }`);
    const result = runner.debug({program, stream:data}, "end");
    assert.equal(result.state, "accepted", name);
    assert.equal(result.registers[1], expected.toString("hex"), name);
    continue;
  }
  const expected = name === "SLH128sPurePrefix"
    ? Buffer.from("\x00\x1eBitcoin/P2MR/SLH-DSA-SHA2-128s").toString("hex")
    : createHash("sha256").update(name).digest("hex");
  const program = assemble(`MAIN { SPECSTR r1 ${name}; VERIFY_EQUAL r1 0x${expected}; }`);
  const result = runner.run({program, stream: hex("")});
  assert.ok(result.ok && !result.successMarker, name);
  assert.equal(result.hashCalls, 0);
}
assert.ok(runner.run({program: hex("0820d0375220"), stream: hex("")}).successMarker);

const arrays = {program: assemble("EMPTY u8 m0[1]; FILL(z\"\") bytes2* m1[2]; FILL(0) u16 m2[3]; MAIN { CONST r0 0xcafe; BWRITE m2 1 r0; }"), stream: hex("")};
assert.deepEqual(runner.debug(arrays, 0).banks, [
  {count: 0, newest: []}, {count: 2, newest: ["", ""]}, {count: 3, newest: ["0000", "0000", "0000"]},
]);
assert.deepEqual(runner.debug(arrays, "end").banks[2], {count: 3, newest: ["0000", "cafe", "0000"]});

const batched = assemble(`ROUTINE f0(r0) RETURNS () { CONST r1 0x; }
  MAIN { REPEAT(0..=1) { BATCH { CALL f0 ARGS 0x78 CLOBBER; } } }`);
const batchInput = {program: batched, stream: hex("")};
const batchReceipt = runner.run(batchInput);
assert.ok(batchReceipt.ok);
assert.equal(batchReceipt.dispatches, 7);
assert.equal(batchReceipt.spent, 13 + Math.ceil(batched.length / 8));
const secondCall = runner.debug(batchInput, 5);
assert.equal(secondCall.ordinal, 1);
assert.equal(secondCall.registers[0], "78");

// A nested call writes into the outer call's working registers. The
// debugger sees those writes before RESTORE keeps just the declared result.
const shadow = {stream: hex(""), program: assemble(`
  ROUTINE f0() RETURNS () { MOVE r2 r0; MOVE r0 b3; }
  ROUTINE f1(r0) RETURNS (r2) { CALL f0 EXEC CLOBBER; VERIFY_EQUAL r0 b3; }
  MAIN { MOVE r0 b1; CALL f1 ARGS 0x02 RESTORE; VERIFY_EQUAL r0 b1; }
`)};
assert.deepEqual(runner.debug(shadow, 5).registers.slice(0, 3), ["03", "", "02"]);
assert.deepEqual(runner.debug(shadow, "end").registers.slice(0, 3), ["01", "", "02"]);
assert.ok(runner.run(shadow).ok);

// Even the full cursor set leaves all slot bytes available and adds no entry charge.
const cursorNames = Array.from({length: 255}, (_, i) => "c" + i);
const fullArena = assemble(`EMPTY u8 m0[520000] CURSORS(${cursorNames.join(", ")}); MAIN {}`);
const fullReceipt = runner.run({program: fullArena, stream: hex("")});
assert.ok(fullReceipt.ok);
assert.equal(fullReceipt.spent, 1 + Math.ceil(fullArena.length / 8));

// Both IDs advance the same write cursor across the initial call and two loop iterations.
const shared = assemble(`FILL(0) u8 m0[4] CURSORS(c0, c1);
  ROUTINE f0() RETURNS () { BWRITE m0 c0+=1 r0; }
  ROUTINE f1(r0) RETURNS () = f0;
  MAIN {
    MOVE r0 b1; CALL f0 EXEC CLOBBER;
    REPEAT(0..=1) { BATCH { CALL f1 ARGS c1+=1 CLOBBER; } }
    BREAD r1 m0 c0; VERIFY_EQUAL r1 b1;
    REPEAT(0..=1) { BREAD r2 m0 c0-=1; }
  }`);
const sharedInput = {program: shared, stream: hex("")};
const sharedEnd = runner.debug(sharedInput, "end");
assert.equal(sharedEnd.state, "accepted");
assert.deepEqual(sharedEnd.banks[0].newest, ["00", "01", "01"]);
assert.deepEqual(sharedEnd.cursors, [{bank: 0, age: 1}, {bank: 0, age: 2}]);
assert.deepEqual(runner.debug(sharedInput, 0).cursors, [{bank: 0, age: 0}, {bank: 0, age: 0}]);

// At input index zero, SINGLE still hashes output zero when a caboose is appended.
const scopes = assemble("MAIN { SIGHASH r0 DEFAULT; SIGHASH r1 SINGLE; }");
const leaf = tagged("TapLeaf", Uint8Array.of(0xda, scopes.length), scopes);
const sibling = Buffer.alloc(32);
const scopesContext = {...delayed.context, controlHex: "db" + sibling.toString("hex"),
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
failedAt(wrongPreimage, "c0a0"); // VERIFY_EQUAL with the payment hash.
const missingSignature = lightningInput(timeout);
missingSignature.stream = missingSignature.stream.slice(0, 64);
failedAt(missingSignature, "0040"); // The second READ of a 64-byte signature.
const wrongSecondSignature = lightningInput(timeout);
wrongSecondSignature.stream[127] ^= 1;
failedAt(wrongSecondSignature, "54f203");
const earlyTimeout = lightningInput(timeout);
earlyTimeout.context.lockTime--;
failedAt(earlyTimeout, "56");
const earlySweep = lightningInput(delayed);
earlySweep.context.sequence--;
failedAt(earlySweep, "57");

const introspection = new Map();
for (const {id} of examples.filter(example => example.kind === "introspection")) {
  const fixture = await readFixture(id);
  const input = {program: hex(fixture.programHex), stream: hex(fixture.streamHex), context: fixture.context};
  checkNamedAssembly(id, input.program, 0xda);
  assert.deepEqual(assemble(fixture.assembly, 0xda), input.program, id + " published assembly");
  const result = runner.run(input);
  assert.ok(result.ok && !result.successMarker, id);
  if (id === "timed-hashlock") assert.equal(result.remaining, 0, "the hashlock accepts on its last tick");
  for (const field of ["witnessBytes", "spent", "remaining", "dispatches", "hashCalls", "hashBlocks"])
    assert.equal(result[field], fixture.expected[field], id + " " + field);
  introspection.set(id, input);
}

const timed = introspection.get("timed-hashlock");
failedAt({...timed, context: {...timed.context, sequence: 5}}, "5702"); // TIMELOCK REL_BLOCKS r2
failedAt({...timed, stream: Buffer.from("citcoin")}, "c1a0"); // VERIFY_EQUAL r1 with the digest

const limit = introspection.get("fee-limit");
// With outputs unchanged, one more input satoshi puts the fee above 1%.
// Require failure at the fee check, before the signature sees the change.
failedAt({...limit, context:{...limit.context, inputAmount:"100001"}}, "5202");

const trigger = introspection.get("introspection-vault-trigger");
const withdraw = introspection.get("introspection-vault-withdraw");
const recover = introspection.get("introspection-vault-recover");
const quine = introspection.get("quine");
const quineResult = runner.debug(quine, "end");
assert.deepEqual(hex(quineResult.registers[8]), quine.program,
                 "the quine reads its complete authenticated program");
const repeatedScript = quine.context.outputHex.slice(18);
assert.equal(quine.context.spentScriptHex, repeatedScript,
             "the quine recreates its spent P2MR script in output zero");
assert.equal(quineResult.registers[4], repeatedScript.slice(4),
             "the quine hashes its authenticated program as the next leaf");
const redirectedQuine = quine.context.outputHex.slice(0, -2)
  + (parseInt(quine.context.outputHex.slice(-2), 16) ^ 1).toString(16).padStart(2, "0");
failedAt({...quine, context: {...quine.context, outputHex: redirectedQuine}}, "ce0d");
const wrongFee = (parseInt(quine.context.outputHex.slice(0, 2), 16) ^ 1)
  .toString(16).padStart(2, "0") + quine.context.outputHex.slice(2);
failedAt({...quine, context: {...quine.context, outputHex: wrongFee}}, "ce0d");
const vaultQuine = introspection.get("introspection-vault-quine");
const {assembly: quineSource} = await readFixture("introspection-vault-quine");
const {sourceAt: quineSourceAt} = assembleWithMap(quineSource);
const joinSource = quineSource.indexOf("JOIN r13 r12 r10 r3 r5 r7 r8;");
assert.ok(joinSource >= 0);
let joinStep;
for (let step = 0, count = runner.run(vaultQuine).dispatches; step < count; step++) {
  if (quineSourceAt(runner.debug(vaultQuine, step).offset)?.from === joinSource) {
    joinStep = step;
    break;
  }
}
assert.notEqual(joinStep, undefined);
assert.ok(withdraw.program.length < 253);
const leafPreimage = "da" + withdraw.program.length.toString(16).padStart(2, "0")
  + Buffer.from(withdraw.program).toString("hex");
assert.equal(runner.debug(vaultQuine, joinStep + 1).registers[13], leafPreimage,
             "the trigger reconstructs the complete delayed withdrawal leaf");
const triggerTx = trigger.context;
assert.equal(vaultQuine.context.outputHex, triggerTx.outputHex,
             "both triggers commit to the same pending withdrawal and recovery leaves");
const pendingOutpoint = hash(hash(Buffer.concat([
  little32(triggerTx.version), hex("01" + triggerTx.outpointHex + "00"), little32(triggerTx.sequence),
  hex("01" + triggerTx.outputHex), little32(triggerTx.lockTime),
]))).toString("hex") + "00000000";
for (const {context} of [withdraw, recover]) {
  assert.equal(context.outpointHex, pendingOutpoint);
  assert.equal(context.spentScriptHex, triggerTx.outputHex.slice(18));
}
assert.equal(triggerTx.controlHex, withdraw.context.controlHex, "the recovery leaf survives the trigger");
failedAt({...withdraw, context: {...withdraw.context, sequence: withdraw.context.sequence - 1}}, "57");
failedAt({...withdraw, context: {...withdraw.context, sequence: withdraw.context.sequence + 1}}, "ce0d");

const wrongSignature = trigger.stream.slice();
wrongSignature[wrongSignature.length - 1] ^= 1;
failedAt({...trigger, stream: wrongSignature}, "54f89e");
const redirected = recover.context.outputHex.slice(0, -2) + "00";
failedAt({...recover, context: {...recover.context, outputHex: redirected}}, "ce0d");
// The digest still authenticates both prehashed openings.
for (const offset of [0, 40]) {
  const wrongOpening = recover.stream.slice();
  wrongOpening[offset] ^= 1;
  failedAt({...recover, stream: wrongOpening}, "ce0d");
}

for (const id of ["matt", "caboose"]) {
  const counter = introspection.get(`introspection-${id}-counter`);
  const forgedState = counter.stream.slice();
  forgedState[forgedState.length - 1]++;
  failedAt({...counter, stream: forgedState}, "ce0d");
  const overflow = counter.stream.slice();
  overflow[overflow.length - 1] = 255;
  failedAt({...counter, stream: overflow}, "cc10");
}
const caboose = introspection.get("introspection-caboose-counter");
const wrongOutput = caboose.context.outputHex.slice(0, -2) + "2b";
failedAt({...caboose, context: {...caboose.context, outputHex: wrongOutput}}, "ce0d");

const delegation = await readFixture("delegation");
const authorized = verifyDelegation(delegation, "signed");
assert.equal(authorized.ok, true, authorized.reason);
assert.deepEqual(authorized.steps.map(({i, pending}) => [i, pending]), [[1, 1], [0, 0]]);
for (const id of mutations.keys()) assert.equal(verifyDelegation(delegation, id).ok, false, id);
const scopeResults = new Map();
for (const [i, sample] of delegation.scopeCases.entries()) {
  const result = verifyDelegation(delegation, i);
  assert.equal(result.ok, sample.valid, sample.notation);
  scopeResults.set(sample.notation, result);
}
const emptyDelegate = scopeResults.get("B(E), E(B,T)").verified[1];
assert.equal(emptyDelegate.target, authorized.verified[0].path[0]);
assert.deepEqual(emptyDelegate.exports, emptyDelegate.path.slice(1));
const rootDelegate = scopeResults.get("B(F,T), F(B,T)").verified[1];
assert.equal(rootDelegate.target, rootDelegate.path.at(-1));
assert.deepEqual(rootDelegate.exports, [rootDelegate.target]);
assert.equal(scopeResults.get("E()").steps.length, 0, "an empty program requires a sibling before the scan");
assert.equal(scopeResults.get("F()").steps[0].pending, 1, "a depth-zero root request has no earlier source");

function local(program, stream = "") {
  return runner.run({program: hex("00" + program), stream: hex(stream)});
}

assert.equal(local("").ok, true);
assert.equal(local("").successMarker, false);
assert.equal(local("f0").successMarker, true);
assert.equal(local("0001", "ab").ok, true);
assert.equal(local("0001", "").ok, false);
assert.equal(local("", "ab").ok, false);
// The current leaf reserves the former SHA1, HASH256 and HASH160 headers.
// The old RIPEMD160 operation byte now encodes MULADD.
for (const kind of [0x0d, 0x0e, 0x0f, 0x10]) {
  const result = local("b1" + kind.toString(16).padStart(2, "0"));
  assert.ok(result.ok && result.successMarker);
}
// The explicit-domain schedule is defined even over a composite modulus.
const ringDomain = "55010f0001000107";  // p=15, a=0, b=1, G=(0,1), n=7
const ringCheck = "00020120bf24100001";
assert.ok(local(ringDomain + ringCheck, "0001" + "00".repeat(32)).ok);
assert.equal(local(ringDomain + ringCheck, "0002" + "00".repeat(32)).ok, false);
for (const descriptor of [
  "010f0001000207",             // Generator off the curve.
  "01100001000107",             // Even modulus.
  "02000f00000001000000010007", // Modulus width is nonminimal.
  "010f0001000101",             // Order is too small.
]) assert.equal(local("55" + descriptor).ok, false, descriptor);
const zeroMessage = "00".repeat(32);
const requireInvalid = "00020120be24100001";
assert.ok(local(ringDomain + requireInvalid, "0002" + zeroMessage).ok);
assert.equal(local(ringDomain + requireInvalid, "0001" + zeroMessage).ok, false);
for (const signature of ["0f01", "0007"])
  assert.equal(local(ringDomain + ringCheck, signature + zeroMessage).ok, false);
assert.equal(local("5501110202000613" + ringCheck, "0001" + zeroMessage).ok, false,
             "p = 1 mod 4 is accepted by LOADCURVE but fails the Schnorr lift");

// Python SighashContext.digest with CODEPOSITION after the one-byte directory.
const sighashes = [
  [0, "dfcddadca5a72fa986a240146f4c5b4b1dea1121e018e7671bfc4df325ecf2be"],
  [1, "75257c38db0952e3b00e538eafd598090431bdf569114bd6b74a5d790e766365"],
  [2, "5fc78354f2b68aeb57be8914f61df41549e4924e752a337966f39a2b274a806a"],
  [3, "e8d16e1df1c1773dc413339935a9d3332f40af427e565546c264ea7a962bd884"],
  [0x81, "2d409a726a7ff74cbad0db4502ee47a3190bb1123f40230ceb7abf69486a9e83"],
  [0x82, "9365df2867f0e7b9cabe91f572ac882b33ad712cfae196709c78eb94d5fe9f3c"],
  [0x83, "b80db035b01c3af23215b28ed622d7a841709c0732dfbc3aa29b4f335b5776c4"],
];
for (const [flag, digest] of sighashes) {
  const code = assemble(`MAIN { SIGHASH r0 ${flag}|CODEPOSITION; READ r1 32; VERIFY_EQUAL r0 r1; }`);
  assert.ok(runner.run({program: code, stream: hex(digest)}).ok);
}
console.log(`WASM matched the reference for ${signed.length} signed spends and ${scan.length} scan vectors.`);
console.log(`WASM matched ${introspection.size} transaction introspection spends and rejected the altered vault and counter spends.`);
console.log(`Delegation verified the signed transaction, ${mutations.size} mutations and ${delegation.scopeCases.length} scope cases.`);

// Each step is a boundary in actual execution. Repeated loop body visits
// have the same byte offset but distinct ordinals, stream positions and data.
function debug(program, stream, step) {
  return runner.debug({program: hex(program), stream: hex(stream)}, step);
}
const loop = "0101025001020f01600111"; // Two reads into m0, followed by MOVE.
const start = debug(loop, "abcd", 0);
assert.equal(start.state, "paused");
assert.equal(start.offset, 3);
assert.equal(start.previousOffset, null);
assert.equal(start.spent, 3);
assert.deepEqual(start.registers, Array(15).fill(""));
const first = debug(loop, "abcd", 1);
assert.equal(first.offset, 6);
assert.equal(first.ordinal, 0);
const second = debug(loop, "abcd", 2);
assert.equal(second.offset, 6);
assert.equal(second.previousOffset, 6);
assert.equal(second.ordinal, 1);
assert.equal(second.streamOffset, 1);
assert.deepEqual(second.banks[0].newest, ["ab"]);
const lastRead = debug(loop, "abcd", 3);
assert.deepEqual(lastRead.banks[0].newest, ["cd", "ab"]);
assert.equal(lastRead.ordinal, null);
assert.deepEqual(debug(loop, "abcd", 2), second);
const finished = debug(loop, "abcd", "end");
assert.equal(finished.state, "accepted");
assert.equal(finished.phase, "exit");
assert.equal(finished.offset, null);
assert.deepEqual(finished.banks[0].newest, ["cd", "ab"]);

const failedRead = debug("0000010001", "ab", "end");
assert.equal(failedRead.state, "rejected");
assert.equal(failedRead.phase, "execute");
assert.equal(failedRead.step, 2);
assert.equal(failedRead.offset, 3);
assert.equal(failedRead.previousOffset, 1);
const beforeRead = debug("0000010001", "ab", failedRead.step - 1);
assert.equal(beforeRead.state, "paused");
assert.equal(beforeRead.offset, failedRead.offset);
assert.equal(beforeRead.spent, failedRead.spent);
assert.equal(beforeRead.streamOffset, failedRead.streamOffset);
assert.equal(failedRead.registers[0], "ab");
assert.equal(debug("000001", "ab", 1).state, "accepted");
assert.equal(debug("000001", "ab", 1).previousOffset, 1);
assert.match(debug("00", "ab", "end").reason, /unread witness/);

// An unchosen IF arm is structurally scanned; its ordinary instructions
// do not appear as executable steps. Reserved success still precedes execution.
const conditional = "005320020200010001";
assert.equal(debug(conditional, "cd", 1).offset, 7);
assert.equal(debug(conditional, "cd", 2).registers[0], "cd");
const marker = debug("0053200100f0", "", 0);
assert.equal(marker.state, "reserved");
assert.equal(marker.phase, "scan");
assert.equal(marker.offset, 5);
assert.equal(marker.step, 0);
assert.deepEqual(marker.registers, []);
const malformed = debug("000001b0", "ab", 0);
assert.equal(malformed.phase, "scan");
assert.equal(malformed.state, "rejected");
assert.equal(malformed.offset, 3);
assert.equal(malformed.dispatches, 0);
assert.equal(debug("00", "", 0).state, "accepted");
assert.equal(local("0001", "ab").ok, true);
console.log("WASM debug boundaries matched execution, control flow, final checks and failure state.");

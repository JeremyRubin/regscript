import assert from "node:assert/strict";
import test from "node:test";
import {assemble, instructionNames} from "./assembly.mjs";
import {completionAt, insertionKey, instructionHelp, instructionTemplate, nextHole} from "./completion.mjs";

function context(line) {
  const pos = line.indexOf("¦");
  assert.ok(pos >= 0);
  return completionAt(line.replace("¦", ""), pos);
}
const words = model => model.options.map(x => x.word);

test("instruction names and help agree with the assembler", () => {
  for (const instruction of instructionNames) assert.ok(instructionHelp(instruction), instruction);
  const model = context("  ha¦x r2");
  assert.deepEqual(words(model), ["HASH", "HASH256", "HASH160"]);
  assert.deepEqual([model.start, model.end], [2, 5]);
  assert.match(model.options[0].detail, /SHA-256/);
  assert.match(instructionHelp("  timelock abs_height r4 # why"), /height/);
  assert.equal(instructionHelp("constructor"), "");
});

test("the entire token is replaced; whitespace, commas and inline comments stay intact", () => {
  const text = " # previous line\r\n  READ r4,32; # comment";
  const caret = text.indexOf("r4") + 1;
  const {start, end} = completionAt(text, caret);
  const completed = text.slice(0, start) + "stack" + text.slice(end);
  assert.equal(completed, " # previous line\r\n  READ stack,32; # comment");
  assert.deepEqual(assemble(completed, 0xe8), Uint8Array.of(15, 32));
  assert.equal(context("READ r0 7; # ha¦"), null);
  assert.equal(context("CONST r0 0x11 ¦# HA"), null);
  assert.deepEqual([completionAt("\nREAD", 0).start, completionAt("\nREAD", 0).end], [0,0]);
});

test("operand completions follow the instruction grammar", () => {
  assert.deepEqual(words(context("READ st¦")), ["stack"]);
  assert.deepEqual(words(context("VERIFY_EQUAL st¦")), []);
  assert.deepEqual(words(context("TIMELOCK rel_¦")), ["REL_BLOCKS", "REL_TIME512"]);
  assert.deepEqual(words(context("SIGHASH r3 all|¦")), ["ALL|ANYONECANPAY"]);
  assert.deepEqual(words(context("LOADCURVE P-¦")), ["P-521"]);
  assert.deepEqual(words(context("MUL r0 st¦")), ["stack"]);
  assert.deepEqual(words(context("SIGSITE h¦")), ["here"]);
  assert.deepEqual(words(context("SIGSITE here r3¦")), ["r3"]);
  assert.deepEqual(words(context("SIGSITE here st¦")), []);
  assert.equal(context("SIGSITE r3 ¦"), null);
  assert.equal(words(context("JOIN stack r0 pop:¦")).at(-1), "pop:63");
  assert.match(context("LOADCURVE EXPLICIT 0x11 ¦").hint, /same width/);
  assert.match(context("READ r1 7¦").hint, /1 to 255/);
  assert.equal(context("READ r1 7 ¦"), null);
});

test("structured instructions and the ordinal reflect enclosing blocks", () => {
  assert.deepEqual(words(context("e¦")), ["EQUAL"]);
  assert.deepEqual(words(context("IF b1 {} e¦")), ["EQUAL", "ELSE"]);
  assert.deepEqual(words(context("IF b1 {} ELSE { e¦")), ["EQUAL"]);
  assert.deepEqual(words(context("# REPEAT(0..=4) {\nMOVE r0 i¦")), []);
  assert.deepEqual(words(context("REPEAT(0..=2){ IF b1 {} MOVE r0 i¦")), ["i"]);
  assert.deepEqual(words(context("REPEAT(0..=2){ READ r0 1; } MOVE r0 i¦")), []);
  assert.deepEqual(words(context("SLICE bytes¦")), ["bytes"]);
  assert.deepEqual(words(context("REPEAT(0..=2){ SLICE bytes¦")), ["bytes", "bytes[i]"]);
});

test("Tab keeps native focus navigation when the list is dismissed, empty, or Shift is held", () => {
  assert.equal(insertionKey({key:"Tab"}, 1, false), true);
  assert.equal(insertionKey({key:"Tab"}, 0, false), false);
  assert.equal(insertionKey({key:"Tab", shiftKey:true}, 1, true), false);
  assert.equal(insertionKey({key:"Tab", isComposing:true}, 1, true), false);
  assert.equal(insertionKey({key:"Enter"}, 1, true), true);
  assert.equal(insertionKey({key:"Enter"}, 1, false), false);
  assert.equal(insertionKey({key:"Enter", metaKey:true}, 1, true), false);
});

test("deque completion follows the directory, section and inherited ordinal", () => {
  assert.deepEqual(completionAt("", 0, 0xda).options.map(x => x.word), ["EMPTY", "FILL", "BUDGET", "ROUTINE", "MAIN", "RAW"]);
  assert.deepEqual(words(context("brea¦")), []);
  assert.deepEqual(words(context("EMPTY u64 b0[6]; EMPTY u8 b¦")), ["b1[1]"]);
  assert.deepEqual(words(context("EMPTY u64 b0[6]; ROUTINE ¦")), ["f0"]);
  assert.deepEqual(words(context("ROUTINE f0 { READ r0 1; } ROUTINE ¦")), ["f1"]);
  assert.deepEqual(words(context("EMPTY u64 b0[6]; ROUTINE f0 { cal¦")), []);
  assert.deepEqual(words(context("EMPTY u64 b0[6]; ROUTINE f0 { MOVE r0 b0[i¦")), ["b0[i]"]);
  assert.deepEqual(words(context("ROUTINE f0 { MOVE r0 i; } MAIN { CALL ¦")), ["f0"]);
  assert.deepEqual(words(context("EMPTY u64 b0[6]; EMPTY bytes32* b1[2]; MAIN { PUSH ¦")), ["b0", "b1"]);
  assert.deepEqual(words(context("EMPTY u64 b0[6]; MAIN { SLICE bytes r0 b0[¦")), []);
  assert.deepEqual(words(context("MAIN{ha¦")), ["HASH", "HASH256"]);
  assert.deepEqual(words(context("MAIN{} ¦")), []);
  assert.deepEqual(words(context("MAIN { REPEAT(0..=3¦")), ["(0..=34)"]);
  for (const name of ["RIPEMD160", "SHA1", "HASH160"])
    assert.equal(context(`MAIN { ${name} ¦`), null);
});

test("budget accepts a unit-bearing amount and precedes the memory directory", () => {
  assert.deepEqual(words(context("BUDGET 12¦")), ["12CU"]);
  assert.deepEqual(words(context("BUDGET 763CU; ¦")), ["EMPTY", "FILL", "ROUTINE", "MAIN"]);
  assert.deepEqual(words(context("BUDGET 763CU; EMPTY u64 b0[6]; MAIN { PUSH ¦")), ["b0"]);
});

test("memory completion matches the initializer to the cell type", () => {
  assert.deepEqual(words(context('FILL(b¦) bytes2* b0[3];')), ['b""']);
  assert.deepEqual(words(context("FILL(0) ¦")), ["u8", "u16", "u32", "u64"]);
  assert.deepEqual(words(context('FILL(b"") ¦')), ["bytes1*", "bytes32*"]);
  assert.deepEqual(words(context('FILL(b"") bytes2* b0[3]; EMPTY u8 ¦')), ["b1[1]"]);
  assert.match(instructionTemplate("FILL"), /^FILL\(‹value:.*›\) /);
});

test("operand hints distinguish slice destinations and memory region operands", () => {
  assert.equal(context("MAIN { SLICE bytes ¦").typeHint, "dst:reg|push(b0)");
  assert.equal(context("MAIN { SLICE bytes r2 r0 0 4 PAD ¦").typeHint, "resultBytes:u8");
  assert.equal(context("EMPTY u64 b0[1]; MAIN { PUSH ¦").typeHint, "region:bN");
});

test("inline holes advance within one statement and skipped operands remain editable", () => {
  let text = instructionTemplate("READ") + " " + instructionTemplate("VERIFY");
  const first = nextHole(text, 0);
  assert.equal(text.slice(...first), "‹dst:reg|push(b0)›");
  text = text.slice(0, first[0]) + "_" + text.slice(first[1]);
  const second = nextHole(text, first[0] + 1);
  assert.equal(text.slice(...second), "‹byteCount:uint›");
  assert.equal(nextHole(text, second[1]), null);
  assert.throws(() => assemble("MAIN { READ _ 1; }"), /unfinished operand/);
});

test("batch headers offer the next cursor and preserve the closing parenthesis", () => {
  const model = context("EMPTY u8 b0[1]; MAIN { BATCH(0..=1, c0:b0, c1:¦) { } }");
  assert.deepEqual(words(model), ["c1:b0"]);
  assert.equal(model.end - model.start, 3);
  assert.equal(instructionTemplate("BATCH"), "BATCH(0..=‹last:u8›, ‹routine:fN›:‹arity:0–15›) { }");
});

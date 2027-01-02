import assert from "node:assert/strict";
import test from "node:test";
import {assemble, instructionNames} from "./assembly.mjs";
import {completionAt, insertionKey, instructionHelp, instructionTemplate, nextHole} from "./completion.mjs";
import {directives} from "./syntax.mjs";

function context(line) {
  const pos = line.indexOf("¦");
  assert.ok(pos >= 0);
  return completionAt(line.replace("¦", ""), pos);
}
const words = model => model.options.map(x => x.word);

test("instruction names and help agree with the assembler", () => {
  for (const instruction of instructionNames) assert.ok(instructionHelp(instruction), instruction);
  const model = context("MAIN { ha¦x r2");
  assert.deepEqual(words(model), ["HASH"]);
  assert.deepEqual([model.start, model.end], [7, 10]);
  assert.match(model.options[0].detail, /SHA-256/);
  assert.match(instructionHelp("  timelock abs_height r4 # why"), /height/);
  assert.equal(instructionHelp("constructor"), "");
});

test("directives keep their bang in completion, help and templates", () => {
  const options = words(context("MAIN { ¦"));
  for (const name of directives) {
    assert.ok(options.includes(name));
    assert.ok(instructionHelp(name));
    assert.equal(instructionHelp(name.slice(0, -1)), "");
    assert.ok(instructionTemplate(name).startsWith(name + " "));
  }
  assert.deepEqual(words(context("raw¦")), ["RAW!"]);
  assert.equal(instructionTemplate("RAW!"), "RAW! ‹value:bytes›;");
  assert.equal(context("MAIN { DATA @payload ¦"), null);
  assert.deepEqual(words(context("MAIN { SLICE BYTES r0 PROGRAM @¦; DATA @ignored 0xff; }")), []);
});

test("the entire token is replaced; whitespace, commas and inline comments stay intact", () => {
  const text = "MAIN { # previous line\r\n  READ r4,32; } # comment";
  const caret = text.indexOf("r4") + 1;
  const {start, end} = completionAt(text, caret);
  const completed = text.slice(0, start) + "push(m0)" + text.slice(end);
  assert.equal(completed, "MAIN { # previous line\r\n  READ push(m0),32; } # comment");
  assert.deepEqual(assemble(completed), Uint8Array.of(0, 15, 32));
  assert.equal(context("READ r0 7; # ha¦"), null);
  assert.equal(context("CONST r0 0x11 ¦# HA"), null);
  assert.deepEqual([completionAt("\nREAD", 0).start, completionAt("\nREAD", 0).end], [0,0]);
});

test("operand completions follow the instruction grammar", () => {
  assert.deepEqual(words(context("MAIN { READ pu¦")), ["push(m0)"]);
  assert.deepEqual(words(context("MAIN { VERIFY_EQUAL st¦")), []);
  assert.deepEqual(words(context("MAIN { TIMELOCK rel_¦")), ["REL_BLOCKS", "REL_TIME512"]);
  assert.deepEqual(words(context("MAIN { SIGHASH r3 all|¦")), ["ALL|ANYONECANPAY", "ALL|CODEPOSITION", "ALL|ANYONECANPAY|CODEPOSITION"]);
  assert.deepEqual(words(context("MAIN { LOADCURVE P-¦")), ["P-521"]);
  assert.deepEqual(words(context("MAIN { MUL r0 pu¦")), ["push(m0)"]);
  assert.deepEqual(words(context("MAIN { SIGHASH r3 r1|¦")), ["r1|CODEPOSITION"]);
  assert.equal(words(context("MAIN { JOIN push(m0) r0 pop(m0):¦")).at(-1), "pop(m0):63");
  assert.deepEqual(words(context("MAIN { CHAIN r0 wi¦")), ["witness"]);
  assert.deepEqual(words(context("MAIN { CHAIN r0 witness r1[¦")), []);
  assert.deepEqual(words(context("MAIN { REPEAT(0..=1) { CHAIN r0 witness r1[¦")), ["r1[i]"]);
  assert.match(context("MAIN { LOADCURVE EXPLICIT 0x11 ¦").hint, /same width/);
  assert.match(context("MAIN { READ r1 7¦").hint, /1 to 255/);
  assert.equal(context("MAIN { READ r1 7 ¦"), null);
});

test("transaction, bank and stream completions follow the selected form", () => {
  assert.deepEqual(words(context("MAIN { TXGET r0 output_s¦")), ["OUTPUT_SCRIPT"]);
  assert.equal(context("MAIN { TXGET r0 INPUT_COUNT ¦"), null);
  assert.deepEqual(words(context("MAIN { TXGET r0 spending_¦")), ["SPENDING_TOTAL"]);
  assert.deepEqual(words(context("MAIN { TXGET r0 tx_¦")), ["TX_FEE"]);
  assert.equal(context("MAIN { TXGET r0 SPENDING_TOTAL ¦"), null);
  assert.equal(context("MAIN { TXGET r0 TX_FEE ¦"), null);
  assert.ok(words(context("MAIN { TXGET r0 INPUT_LEAFHASH ¦")).includes("b0"));
  assert.match(instructionHelp("PATH TAPBRANCH r3 r1 m0 r2"), /u256/);
  assert.deepEqual(words(context("MAIN { PATH tap¦")), ["TAPBRANCH"]);
  assert.deepEqual(words(context("MAIN { PATH TAPBRANCH pu¦")), []);
  assert.deepEqual(words(context("MAIN { PATH TAPBRANCH r0 r1 ¦")), ["m0"]);
  assert.deepEqual(words(context("MAIN { TRIM m0 a¦")), ["ALL"]);
  assert.equal(context("MAIN { TRIM m0 ALL ¦"), null);
  assert.deepEqual(words(context("MAIN { SHA256STREAM ¦")), ["UPDATE", "FINALIZE"]);
  assert.deepEqual(words(context("MAIN { SHA256STREAM FINALIZE r0 ¦")), ["32", "16"]);
  assert.deepEqual(words(context("MAIN { SHA256STREAM FINALIZE r0 16 i¦")), ["IV"]);
  assert.deepEqual(words(context("MAIN { SHA256STREAM UPDATE r0 i¦")), ["IV"]);
  assert.deepEqual(words(context("MAIN { SHA256STREAM FINALIZE r0 16 IV fr¦")), ["FRAMED"]);
  assert.deepEqual(words(context("MAIN { JOIN r0 fr¦")), ["FRAMED"]);
  assert.deepEqual(words(context("MAIN { JOIN r0 r1 fr¦")), []);
  assert.equal(words(context("MAIN { JOIN r0 FRAMED pop(m0):¦")).at(-1), "pop(m0):64");
  assert.equal(words(context("MAIN { SHA256STREAM FINALIZE r0 16 IV FRAMED b1 pop(m0):¦")).at(-1), "pop(m0):63");
  assert.equal(words(context("MAIN { SHA256STREAM UPDATE r0 r1 pop(m0):40 pop(m0):¦")).at(-1), "pop(m0):24");
  assert.deepEqual(words(context("MAIN { SPECSTR r0 tapleaf¦")), ["TapLeaf", "TapLeafMidstate"]);
});

test("typed byte literals are offered only for literal operands", () => {
  assert.deepEqual(words(context("MAIN { CONST r1 ¦")), ["u64le", "u64be", "ascii"]);
  assert.deepEqual(words(context("MAIN { VERIFY_EQUAL r0 u¦")), ["u64le", "u64be"]);
  assert.deepEqual(words(context("MAIN { DATA! @x as¦")), ["ascii"]);
  assert.deepEqual(words(context("MAIN { MOVE r0 as¦")), []);
  const first = "ROUTINE f0(r0, r1) RETURNS () { VERIFY r1; } MAIN { CALL f0 ARGS ";
  assert.deepEqual(words(context(first + 'ascii( "one, # }; two" ) a¦')), ["ascii"]);
  assert.deepEqual(words(context(first + 'ascii("one two") u64be( 3 ) ¦')), ["CLOBBER", "RESTORE"]);
});

test("quoted punctuation cannot end a statement or declare a label during completion", () => {
  const input = 'MAIN { CONST r0 ascii("AS @fake; } \\" #") AS @real; SLICE BYTES r1 PROGRAM ';
  const choices = context(input + '@¦; DATA! @more ascii("DATA! @bad"); }');
  assert.deepEqual(words(choices), ["@real", "@more"]);
  assert.equal(choices.start, input.length);
  assert.deepEqual(words(context('MAIN { CONST r0 ascii("unfinished; REA¦')), []);
  assert.equal(context('MAIN { CONST r0 ascii("#"); # REA¦'), null);
});

test("structured instructions and the ordinal reflect enclosing blocks", () => {
  assert.deepEqual(words(context("MAIN { e¦")), ["EQUAL"]);
  assert.deepEqual(words(context("MAIN { IF b1 {} e¦")), ["EQUAL", "ELSE"]);
  assert.deepEqual(words(context("MAIN { IF b1 {} ELSE { e¦")), ["EQUAL"]);
  assert.deepEqual(words(context("MAIN { # REPEAT(0..=4) {\nMOVE r0 i¦")), []);
  assert.deepEqual(words(context("MAIN { REPEAT(0..=2){ IF b1 {} MOVE r0 i¦")), ["i"]);
  assert.deepEqual(words(context("MAIN { REPEAT(0..=2){ READ r0 1; } MOVE r0 i¦")), []);
  assert.deepEqual(words(context("MAIN { SLICE bytes¦")), ["bytes"]);
  assert.deepEqual(words(context("MAIN { REPEAT(0..=2){ SLICE bytes¦")), ["bytes", "bytes[i]"]);
});

test("UNROLL! suggests an assembly-time range and inherits any runtime ordinal", () => {
  assert.deepEqual(words(context("MAIN { unr¦")), ["UNROLL!"]);
  assert.deepEqual(words(context("ROUTINE f0() RETURNS () { IF b1 { unr¦")), ["UNROLL!"]);
  assert.deepEqual(words(context("MAIN { BATCH { unr¦")), []);
  assert.deepEqual(words(context("unr¦")), []);
  assert.deepEqual(words(context("MAIN { UNROLL! r0 IN 0..4 { dat¦")), []);
  assert.deepEqual(words(context("MAIN { UNROLL! r0 IN 0..4 { codeb¦")), []);
  assert.match(instructionHelp("UNROLL!"), /eight-byte little-endian word/);
  assert.equal(instructionTemplate("UNROLL!"), "UNROLL! ‹index:reg|_› IN 0..‹end:uint64› { }");
  assert.deepEqual(words(context("MAIN { UNROLL! _¦")), ["_"]);
  assert.deepEqual(words(context("MAIN { UNROLL! _ i¦")), ["IN"]);
  assert.deepEqual(words(context("MAIN { VERIFY _¦")), []);
  assert.deepEqual(words(context("MAIN { UNROLL! r14¦")), ["r14"]);
  assert.deepEqual(words(context("MAIN { UNROLL! r0 i¦")), ["IN"]);
  assert.match(context("MAIN { UNROLL! r0 IN 0..12¦").hint, /end is excluded/);
  assert.deepEqual(words(context("MAIN { UNROLL! r0 IN 0..12 st¦")), ["STEP"]);
  assert.match(context("MAIN { UNROLL! r0 IN 0..12 STEP ¦").hint, /defaults to 1/);
  const body = "UNROLL! r0 IN 0..12 STEP 3 { ADD r1 r0 i¦";
  assert.deepEqual(words(context("MAIN { " + body)), []);
  assert.deepEqual(words(context("MAIN { REPEAT(0..=1) { " + body)), ["i"]);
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
  assert.deepEqual(completionAt("", 0, 0xda).options.map(x => x.word), ["EMPTY", "FILL", "BUDGET", "ROUTINE", "MAIN", "RAW!", "ASSERT!"]);
  assert.deepEqual(words(context("brea¦")), []);
  assert.deepEqual(words(context("EMPTY u64 m0[6]; EMPTY u8 m¦")), ["m1[1]"]);
  assert.deepEqual(words(context("EMPTY u64 m0[6]; ROUTINE ¦")), ["f0"]);
  assert.deepEqual(words(context("ROUTINE f0() RETURNS () { READ r0 1; } ROUTINE ¦")), ["f1"]);
  assert.deepEqual(words(context("EMPTY u64 m0[6]; ROUTINE f0() RETURNS () { cal¦")), []);
  assert.deepEqual(words(context("EMPTY u64 m0[6]; ROUTINE f0() RETURNS () { MOVE r0 m0[i¦")), ["m0[i]"]);
  assert.deepEqual(words(context("ROUTINE f0() RETURNS () { MOVE r0 i; } MAIN { CALL ¦")), ["f0"]);
  assert.deepEqual(words(context("EMPTY u64 m0[6]; EMPTY bytes32* m1[2]; MAIN { PUSH ¦")), ["m0", "m1"]);
  assert.deepEqual(words(context("EMPTY u64 m0[6]; MAIN { SLICE bytes r0 m0[¦")), []);
  assert.deepEqual(words(context("MAIN{ha¦")), ["HASH"]);
  assert.deepEqual(words(context("MAIN{} ¦")), ["ASSERT!"]);
  assert.deepEqual(words(context("MAIN { REPEAT(0..=3¦")), ["(0..=34)"]);
  for (const name of ["RIPEMD160", "SHA1", "HASH160"])
    assert.equal(context(`MAIN { ${name} ¦`), null);
});

test("budget accepts a unit-bearing amount and precedes the memory directory", () => {
  assert.deepEqual(words(context("BUDGET 12¦")), ["12CU"]);
  assert.deepEqual(words(context("BUDGET 763CU; ¦")), ["EMPTY", "FILL", "ROUTINE", "MAIN", "ASSERT!"]);
  assert.deepEqual(words(context("BUDGET 763CU; EMPTY u64 m0[6]; MAIN { PUSH ¦")), ["m0"]);
});

test("memory completion matches the initializer to the cell type", () => {
  assert.deepEqual(words(context('FILL(z¦) bytes2* m0[3];')), ['z""']);
  assert.deepEqual(words(context("FILL(0) ¦")), ["u8", "u16", "u32", "u64", "u256"]);
  assert.deepEqual(words(context('FILL(z"") ¦')), ["bytes1*", "bytes32*"]);
  assert.deepEqual(words(context('FILL(z"") bytes2* m0[3]; EMPTY u8 ¦')), ["m1[1]"]);
  assert.match(instructionTemplate("FILL"), /^FILL\(‹value:.*›\) /);
});

test("operand hints distinguish slice destinations and memory region operands", () => {
  assert.equal(context("MAIN { SLICE bytes ¦").typeHint, "dst:reg|push(m0)");
  assert.equal(context("MAIN { SLICE bytes r2 r0 0 4 PAD ¦").typeHint, "resultBytes:u8");
  assert.equal(context("EMPTY u64 m0[1]; MAIN { PUSH ¦").typeHint, "region:mN");
});

test("code block suggestions follow statement scope and named PROGRAM slices", () => {
  assert.equal(instructionTemplate("CODEBLOCK!"), "CODEBLOCK! ‹name:@label› { }");
  assert.deepEqual(words(context("MAIN { CODEBLOCK! @outer { codeb¦")), ["CODEBLOCK!"]);
  assert.deepEqual(words(context("ROUTINE f0() RETURNS () { codeb¦")), ["CODEBLOCK!"]);
  assert.deepEqual(words(context("MAIN { BATCH { codeb¦")), []);
  assert.deepEqual(words(context("codeb¦")), []);
  assert.deepEqual(words(context("MAIN { SLICE bits r0 pro¦")), []);
  assert.deepEqual(words(context("MAIN { SLICE bytes r0 pro¦")), ["PROGRAM"]);
  const src = "MAIN { CODEBLOCK! @Body { CONST r0 0x01 AS @data; } # CODEBLOCK! @ignored\nSLICE BYTES r1 PROGRAM ";
  assert.deepEqual(words(context(src + "@¦; CODEBLOCK! @body { READ r2 1; } }")), ["@Body", "@data", "@body"]);
  assert.deepEqual(words(context(src + "@Body.¦")), ["@Body.start", "@Body.end", "@Body.length"]);
  assert.deepEqual(words(context(src + "0 @d¦")), ["@data.length"]);
  assert.equal(context(src + "@Body[1..] ¦"), null);
  assert.equal(context(src + "0 4 ¦"), null);
});

test("ASSERT! offers final layout properties and comparisons outside batches", () => {
  assert.equal(instructionTemplate("ASSERT!"), "ASSERT! ‹layout:property› ‹comparison:operator› ‹expected:uint›;");
  assert.deepEqual(words(context("MAIN { BATCH { ass¦")), []);
  assert.deepEqual(words(context("MAIN { UNROLL! _ IN 0..2 { ass¦")), ["ASSERT!"]);
  assert.deepEqual(words(context("ASSERT! program.¦")), ["PROGRAM.length", "PROGRAM.pages"]);
  const src = 'ASSERT! @Hot¦; MAIN { DATA! @Hot ascii("AS @Hotfalse"); CODEBLOCK! @hot { VERIFY b1; } }';
  assert.deepEqual(words(context(src)), ["@Hot.start", "@Hot.end", "@Hot.length", "@Hot.pages"]);
  assert.deepEqual(words(context("MAIN {} ASSERT! PROGRAM.pages ¦")), ["==", "!=", "<=", ">=", "<", ">"]);
  assert.equal(context("MAIN {} ASSERT! PROGRAM.length <= ¦").typeHint, "expected:uint");
  assert.deepEqual(words(context("MAIN { IF b1 {} ASSERT! PROGRAM.pages == 1; el¦")), ["ELSE"]);
});

test("DATA! completion names a literal payload for forward PROGRAM references", () => {
  assert.deepEqual(words(context("MAIN { dat¦")), ["DATA!"]);
  assert.deepEqual(words(context("ROUTINE f0() RETURNS () { dat¦")), ["DATA!"]);
  assert.deepEqual(words(context("MAIN { BATCH { dat¦")), []);
  assert.deepEqual(words(context("dat¦")), []);
  assert.equal(instructionTemplate("DATA!"), "DATA! ‹name:@label› ‹payload:bytes›;");
  assert.match(context("MAIN { DATA! @payload 0x¦").hint, /empty payload/);
  const src = "MAIN { SLICE BYTES r0 PROGRAM @¦; DATA! @Blob 0xff; # DATA! @ignored\n}";
  assert.deepEqual(words(context(src)), ["@Blob"]);
});

test("DEADCODE! offers a named block and exposes its payload to PROGRAM slices", () => {
  assert.deepEqual(words(context("MAIN { dead¦")), ["DEADCODE!"]);
  assert.deepEqual(words(context("ROUTINE f0() RETURNS () { dead¦")), ["DEADCODE!"]);
  assert.deepEqual(words(context("MAIN { BATCH { dead¦")), []);
  assert.deepEqual(words(context("dead¦")), []);
  assert.equal(instructionTemplate("DEADCODE!"), "DEADCODE! ‹name:@label› { }");
  assert.equal(context("MAIN { DEADCODE! @¦").signature, "DEADCODE! @name { ... }");
  assert.match(instructionHelp("DEADCODE! @check {"), /DATA! payload/);
  const src = "MAIN { SLICE BYTES r0 PROGRAM @¦; DEADCODE! @check { READ r1 1; } }";
  assert.deepEqual(words(context(src)), ["@check"]);
});

test("inline holes advance within one statement and skipped operands remain editable", () => {
  let text = instructionTemplate("READ") + " " + instructionTemplate("VERIFY");
  const first = nextHole(text, 0);
  assert.equal(text.slice(...first), "‹dst:reg|push(m0)›");
  text = text.slice(0, first[0]) + "_" + text.slice(first[1]);
  const second = nextHole(text, first[0] + 1);
  assert.equal(text.slice(...second), "‹byteCount:uint›");
  assert.equal(nextHole(text, second[1]), null);
  assert.throws(() => assemble("MAIN { READ _ 1; }"), /unfinished operand/);
});

test("routine and call completion follow prefix parameters, sparse returns and legal targets", () => {
  const first = "ROUTINE f0(r0, r1) RETURNS (r2) { MOVE r2 r1; } ";
  const both = first + "ROUTINE f1() RETURNS () = f0; ";
  assert.deepEqual(words(context("ROUTINE f0(r0, ¦")), ["r1"]);
  assert.deepEqual(words(context("ROUTINE f0() RET¦")), ["RETURNS"]);
  assert.deepEqual(words(context("ROUTINE f0() RETURNS (r12, ¦")), ["r13", "r14"]);
  assert.deepEqual(words(context(first + "ROUTINE f1() RETURNS () = ¦")), ["f0"]);
  assert.deepEqual(words(context(first + "ROUTINE f1() RETURNS () { CALL ¦")), ["f0"]);
  assert.deepEqual(words(context(first + "ROUTINE f1() RETURNS () { CALL f0 ARGS 0x 0x ¦")), ["CLOBBER"]);
  assert.deepEqual(words(context(both + "MAIN { CALL f0 ¦")), ["ARGS"]);
  assert.deepEqual(words(context(both + "MAIN { CALL f1 ¦")), ["EXEC"]);
  assert.deepEqual(words(context(both + "MAIN { CALL f1 EXEC ¦")), ["CLOBBER", "RESTORE"]);
  assert.deepEqual(words(context(both + "MAIN { BATCH { ¦")), ["CALL"]);
  assert.deepEqual(words(context(both + "MAIN { BATCH { CALL f0 ARGS 0x 0x ¦")), ["CLOBBER"]);
  assert.equal(instructionTemplate("BATCH"), "BATCH { }");
});

test("memory declarations offer the next cursor and operations use its declared region", () => {
  const first = "EMPTY u8 m0[2] CURSORS(c0, c1); ";
  assert.deepEqual(words(context(first + "FILL(0) u8 m1[3] cur¦")), ["CURSORS(c2)"]);
  const next = context(first + "FILL(0) u8 m1[3] CURSORS(c2, c¦);");
  assert.deepEqual(words(next), ["c3"]);
  assert.equal(next.end - next.start, 1);
  const source = first + "FILL(0) u8 m1[3] CURSORS(c2); ";
  assert.deepEqual(words(context(source + "ROUTINE f0() RETURNS () { BREAD r0 long:m0 c¦")), ["c0", "c1"]);
  assert.deepEqual(words(context(source + "MAIN { BWRITE m1 c¦")), ["c2"]);
  assert.deepEqual(words(context(source + "MAIN { BWRITE m1 c2+¦")), ["c2+=1"]);
  assert.deepEqual(words(context(source + "ROUTINE f0(r0) RETURNS () { VERIFY r0; } MAIN { BATCH { CALL f0 ARGS c¦")), ["c0", "c1", "c2"]);
});

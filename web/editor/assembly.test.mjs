import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import test from "node:test";
import {assemble, assembleWithMap, AssemblyError, disassemble} from "./assembly.mjs";

const encode = source => Buffer.from(assemble(`MAIN {
${source}
}`)).subarray(1).toString("hex");
const decode = hex => disassemble(Buffer.from("00" + hex, "hex")).split("\n").slice(1, -1).map(line => line.slice(2)).join("\n");

test("unsupported leaves cannot bypass the release scan", () => {
    assert.throws(() => assemble("RAW! 0xf0;", 0xe8), /0xda/);
    assert.throws(() => disassemble(Uint8Array.of(0), 0xe8), /0xda/);
});

test("grouped ALU fields preserve ordered operations and simplify equivalent literals", () => {
    const names = ["ADD", "SUB", "NUMEQUAL", "LT", "AND", "OR", "XOR", "EQUAL", "BOOLAND", "BOOLOR"];
    const pairs = ["0011", "0031", "0051", "0071", "2011", "2031", "2051", "2071", "4011", "4031"];
    for (const [index, name] of names.entries()) {
        const body = `${name} r0 r0 b1;`, hex = "80" + pairs[index];
        assert.equal(encode(body), hex);
        assert.equal(decode(hex), body);
    }
    assert.equal(encode("ADD push(m0) r1 r2;"), "8f0102");
    assert.equal(encode("ADD r0 z256 r0;"), encode("ADD r0 r0 b0;"));
    assert.equal(encode("BOOLAND r1 b15 z2;"), encode("BOOLAND r1 b1 b0;"));
    assert.notEqual(encode("EQUAL r0 z2 b1;"), encode("EQUAL r0 b0 b1;"));
    assert.notEqual(encode("LT r0 b1 r0;"), encode("LT r0 r0 b1;"));
    assert.equal(encode("REPEAT(0..=1) { SUB r3 m0[0] i; }"), "5001038328af");
});

test("MOVE is exactly a one-scalar unframed JOIN", () => {
    assert.equal(encode("MOVE r0 b1;"), "600111");
    assert.equal(encode("JOIN r0 b1;"), "600111");
    assert.equal(decode("600111"), "MOVE r0 b1;");
    assert.equal(decode("608111"), "JOIN r0 FRAMED b1;");
    assert.equal(decode("600180"), "JOIN r0 pop(m0):1;");
});

test("ALU markers require both bytes and retired policy codes stop after the kind", () => {
    for (const marker of ["80f820", "8fffff", "b002", "b004", "bf15", "b125", "be27"])
        assert.throws(() => encode(`RAW! 0x${marker};`), /SUCCESS/);
    for (const truncated of ["80", "8fff"])
        assert.throws(() => encode(`RAW! 0x${truncated};`), /Truncated/);
});

test("short Schnorr checks use four nibbles for register operands", () => {
    for (const [expected, nibble] of [["r0", "0"], ["r13", "d"], ["0", "e"], ["1", "f"]]) {
        const source = `BIP340SCHNORRVERIFY ${expected} r14 r1 r2;`;
        const hex = "54" + nibble + "e12";
        assert.equal(encode(source), hex);
        assert.equal(decode(hex), source);
    }
    assert.equal(encode("BIP340SCHNORRVERIFY 1 r0 r1 z32;"), "bf2400012c");
    assert.throws(() => decode("bf24000102"), /Nonminimal/);
    for (const bad of ["r14", "push(m0)", "2", "b1"])
        assert.throws(() => encode(`BIP340SCHNORRVERIFY ${bad} r0 r1 r2;`), AssemblyError);
    assert.throws(() => encode("BIP340SCHNORR r3 r0 r1 r2;"), AssemblyError);
});

test("word loads and conversions round-trip with explicit encodings", () => {
    const source = ["LOAD32 r1;", "LOADCOMPACT push(m0);", "PACKCOMPACT r2 r1;",
        "UNPACK r3 r2 scriptnum;", "PACK r4 r3 ule;", "UNPACK r5 b3 ube;"].join("\n");
    const bytes = "b12abf2bd2b1d382d463d5af13";
    assert.equal(encode(source), bytes);
    assert.equal(decode(bytes), source);
    assert.throws(() => encode("UNPACK r0 r1 typo;"), AssemblyError);
    assert.throws(() => decode("d05f00"), /Nonminimal/);
});

test("accidental success markers and malformed assembly get source line diagnostics", () => {
    for (const [source, line] of [
        ["TRUTH r0 r1;", 1], ["READ r15 4;", 1], ["VERIFY r0 r1;", 1], ["VERIFY_EQUAL stack z0;", 1],
        ["READ r0 5;\nSHA256 r1 r0;", 2], ["CONST r0 0xf;", 1],
        ["LOADCURVE 2;", 1], ["TIMELOCK RESERVED1 b0;", 1], ["MOVE r0 i;", 1],
        ["REPEAT(0..=256) {\n}", 1], ["IF r0 {\nRAW! 0x00;", 1],
        ["IF b1 {\n} ELSE {\n} ELSE {\n}", 3], ["REPEAT(0..=2) {\n}", 2]
    ]) assert.throws(() => assemble(`MAIN { ${source} }`), e => e instanceof AssemblyError && e.line === line, source);
    for (const marker of ["5a", "5b"]) {
        assert.throws(() => encode(`RAW! 0x${marker};`), /SUCCESS/);
        assert.throws(() => encode(`IF b0 { RAW! 0x${marker}52; }`), /SUCCESS/);
    }
    assert.throws(() => decode("b0"), /Truncated/);
    assert.throws(() => decode("20fd0000"), /Nonminimal/);
});

test("byte offsets map to original source lines through both arms and counted loops", () => {
    const source = ["MAIN { # program", "", "IF b1 {", "  REPEAT(0..=3) {", "    READ r1 7;", "  }",
        "} ELSE {", "  # alternate", "  RAW! 0x0001d200;", "}", "MOVE r0 b0;", "} # done"].join("\r\n");
    const {bytes, sourceLineAt} = assembleWithMap(source);
    assert.deepEqual(bytes, assemble(source));
    const expected = [1, 3, 3, 3, 3, 4, 4, 4, 5, 5, 9, 9, 9, 9, 11, 11, 11];
    assert.deepEqual(Array.from(bytes, (_, i) => sourceLineAt(i)), expected);
    for (const invalid of [-1, bytes.length, bytes.length + 1, null, undefined, 1.5])
        assert.equal(sourceLineAt(invalid), null);
    assert.equal(assembleWithMap("# empty\nMAIN {}").sourceLineAt(1), null);
});

test("REPEAT stores the inclusive last ordinal", () => {
    for (const [last, byte] of [[0, "00"], [1, "01"], [255, "ff"]]) {
        const source = `REPEAT(0..=${last}) {\n  READ r0 1;\n}`;
        assert.equal(encode(source), `50${byte}020001`);
        assert.equal(decode(encode(source)), source);
    }
});

test("source mapping includes extended IF lengths and skips zero-byte source lines", () => {
    const yes = "0001".repeat(127);
    const source = ["MAIN { IF r1 {", "RAW! 0x" + yes + ";", "} ELSE {", "RAW! 0x;", "MOVE r0 b0;", "}", "READ r0 16; }"].join("\n");
    const {bytes, sourceLineAt} = assembleWithMap(source);
    assert.deepEqual(bytes, assemble(source));
    assert.deepEqual([0, 6, 7, 260, 261, 262, 263, 264, 265, 266].map(sourceLineAt),
                     [1, 1, 2, 2, 5, 5, 5, 7, 7, null]);
});

test("SIGHASH operands round-trip in two bytes", () => {
    for (const [operand, hex] of [["DEFAULT", "00"], ["r0", "10"], ["r14|CODEPOSITION", "2e"],
        ["ALL|ANYONECANPAY|CODEPOSITION", "0d"]]) {
        const source = `SIGHASH r0 ${operand};`;
        assert.equal(encode(source), "d0" + hex);
        assert.equal(decode("d0" + hex), source);
    }
    for (const operand of ["0x10", "r15", "0x40", "r1|ANYONECANPAY"])
        assert.throws(() => encode(`SIGHASH r0 ${operand};`));
    assert.throws(() => decode("d02f"), /Unassigned/);
});

const deque = 0xda;

test("the default register leaf has a bank and routine directory", () => {
    for (const cu of [0, 763, 4000000]) {
        const asm = `BUDGET ${cu}CU;\nEMPTY u128 m0[16];\nMAIN {\n}`;
        assert.equal(disassemble(assemble(asm)), asm);
    }
    assert.deepEqual([...assemble("BUDGET 695CU; EMPTY u128 m0[16]; MAIN {}")], [0x81, 0xb7, 5, 16, 16]);
    for (const invalid of ["BUDGET 4000001CU;", "BUDGET 763;", "BUDGET 763CU extra;", "BUDGET -1CU;",
        "BUDGET 0CU; BUDGET 1CU;", "EMPTY u8 m0[1]; BUDGET 763CU;"]) {
        assert.throws(() => assemble(invalid + " MAIN {}"), AssemblyError);
    }
    const mapped = assembleWithMap("BUDGET 763CU;\nMAIN {\n  READ r2 64; }");
    assert.deepEqual([0, 1, 2, 3, 4].map(mapped.sourceLineAt), [1, 1, 1, 3, 3]);
    assert.deepEqual([...assemble("MAIN {}")], [0]);
    assert.equal(disassemble(Uint8Array.of(0)), "MAIN {\n}");
    assert.equal(assembleWithMap("MAIN {}").sourceLineAt(0), 1);
    assert.throws(() => assemble("READ r0 1;"), /Expected a declaration or MAIN/);
});

test("declared bank operations, shared routine ordinal and fused selectors round-trip", () => {
    const source = [
        "EMPTY u64 m0[6];", "EMPTY bytes32* m1[3];", "ROUTINE f0() RETURNS () {", "  MOVE r0 i;", "  BREAD r4 m0 2i+7;", "}",
        "MAIN {", "  PUSH m0 r1;", "  WRITE m1 r0;", "  BREAD r1 long:m0 long:5;",
        "  BREAD r2 long:m1 long:330;", "  POP r2 m0;", "  POPFRONT r3 m0;", "  COUNT r4 m0;",
        "  REPEAT(0..=5) {", "    CALL f0 EXEC CLOBBER;", "    ADD r5 m0[i] m1[oldest+i];", "  }",
        "  JOIN r1 m1[0] m0[5];", "  BREAD r0 m1 r3;", "}"
    ].join("\n");
    const bytes = Buffer.from("0a0806a8040360600130b440d7" +
        "b160b051b1a000ff05b2a001ffca02b270b380b490" +
        "5005055c00850eff61024845b041c3", "hex");
    assert.equal(disassemble(bytes, deque), source);
    const result = assembleWithMap(source, deque);
    assert.deepEqual(Buffer.from(result.bytes), bytes);
    assert.deepEqual([0, 6, 7, 9, 10, 12, 13, 14, bytes.length-1].map(result.sourceLineAt),
                     [1, 3, 4, 4, 5, 5, 8, 8, 20]);
});

test("BREAD and BWRITE use compact immediate ages and preserve explicit long forms", () => {
    for (const [age, wire] of [
        [63, "3f"], [64, "f000"], [71, "f700"], [72, "f001"], [2111, "f7ff"], [2112, "ffc010"],
        ["long:64", "ff40"], ["long:2111", "ffbf10"]
    ]) {
        const source = `MAIN {\n  BREAD r0 m0 ${age};\n  BWRITE m0 ${age} r1;\n}`;
        const bytes = Buffer.from(`00b040${wire}b1a600${wire}`, "hex");
        assert.deepEqual(Buffer.from(assemble(source)), bytes);
        assert.equal(disassemble(bytes), source);
    }
    assert.throws(() => disassemble(Buffer.from("00b040f0", "hex")), /Truncated/);
});

test("deque directory, routine and selector diagnostics retain line and byte context", () => {
    for (const [source, line] of [
        ["MAIN", 1], ["EMPTY u0 m0[1]; MAIN {}", 1], ["EMPTY bytes520* m0[1000]; MAIN {}", 1],
        ["ROUTINE f0() RETURNS () {} MAIN {}", 1], ["ROUTINE f0() RETURNS () {\nSIGHASH r0 r15; } MAIN {}", 2],
        ["ROUTINE f0() RETURNS () {\nCALL f0 EXEC CLOBBER; } MAIN {}", 2], ["MAIN {\nCALL f0 EXEC CLOBBER; }", 2],
        ["\nIF r0 {} MAIN {}", 2], ["MAIN {}\nROUTINE f0() RETURNS () {}", 2],
        ["MAIN {\nSLICE BITS r0 m0[0] 0 4 PAD 1; }", 2],
        ["MAIN {\nBREAD stack b0 0; }", 2], ["MAIN {\nBREAD r0 b0 i+4; }", 2],
        ["MAIN {\nMOVE r0 m8[0]; }", 2], ["MAIN {\nMOVE r0 m0[6]; }", 2],
        ["RAW! 0x01;\nMAIN {}", 2]
    ]) assert.throws(() => assemble(source, deque), e => e instanceof AssemblyError && e.line === line, source);
    for (const [hex, reason] of [
        ["80800000", /Nonminimal ULEB128/], ["088000", /Nonminimal ULEB128/],
        ["0800", /Empty routine/], ["101020f0", /Truncated routine/],
        ["005c00", /undeclared routine/], ["08205e0000", /RESTORE/],
        ["0810b0", /Truncated/], ["00bf60", /named register/],
        ["0053100500b040ff8000", /Nonminimal ULEB128/]
    ]) assert.throws(() => disassemble(Buffer.from(hex, "hex"), deque), reason, hex);
    assert.doesNotThrow(() => assemble("EMPTY u4160 m0[1000]; MAIN {}", deque));
    assert.doesNotThrow(() => assemble("EMPTY bytes518* m0[1000]; MAIN {}", deque));
});

test("unassigned policy bytes terminate the scan in either main or a routine", () => {
    for (const kind of [0x03, 0x0d, 0x0e, 0x0f, 0x13, 0x14, 0x18, 0x19, 0x1a, 0x23]) {
        const main = Uint8Array.of(0, 0xbf, kind, 0xb0);
        assert.throws(() => assemble(disassemble(main, deque), deque), /SUCCESS/);
        const routine = Uint8Array.of(16, 32, 16, 0xb0, kind, 0x53, 0xb0);
        const source = disassemble(routine, deque);
        assert.match(source, /SUCCESS in routine f0/);
        assert.throws(() => assemble(source, deque), /SUCCESS/);
    }
});

test("final assembly checks RAW!, skipped code and unused routines for scan failures and SUCCESS", () => {
    assert.throws(() => assembleWithMap("# invalid directory\nRAW! 0x80;"), /Line 2:.*Truncated/);
    assert.deepEqual([...assemble("RAW! 0x005211;")], [0, 0x52, 0x11]);
    for (const hex of ["005a", "0830b0150053110101f0ff", "08205c005220", "1020005c015220",
        "1020205c0152115220", "08305d00ff5220", "08205d00"]) {
        const source = disassemble(Buffer.from(hex, "hex"));
        assert.match(source, /SUCCESS/);
        assert.throws(() => assemble(source), /SUCCESS/);
    }
    assert.throws(() => assemble("MAIN { IF b0 { RAW! 0x5a; } }"), /SUCCESS/);
    assert.throws(() => assemble("MAIN { RAW! 0x5c; RAW! 0x00; }"), /undeclared routine/);
    assert.throws(() => assemble("ROUTINE f0() RETURNS () { RAW! 0x5e00; } MAIN {}"), /RESTORE/);
    assert.throws(() => disassemble(Buffer.from("08415c000001f0", "hex")), /Truncated/);
});

test("batch calls preserve signed cursor deltas, record offsets and the terminator", () => {
    const source = ["EMPTY u64 m0[4] CURSORS(c0);", "ROUTINE f0(r0) RETURNS () {", "  PUSH m0 r0;", "}", "MAIN {", "  BATCH {",
        "    CALL f0 ARGS 0x0000000000000001 CLOBBER;", "    CALL f0 ARGS c0+=2 CLOBBER;", "    CALL f0 ARGS c0-=1 CLOBBER;",
        "    CALL f0 ARGS c0 CLOBBER;", "  }", "}"].join("\n");
    const raw = Buffer.from("0988200421b0605d" + "0000080000000000000001" +
                            "000104000101000100ff", "hex");
    const {bytes, sourceLineAt} = assembleWithMap(source, deque);
    assert.deepEqual(Buffer.from(bytes), raw);
    assert.equal(disassemble(raw, deque), source);
    assert.deepEqual([5, 7, 8, 18, 19, 22, 25, 28].map(sourceLineAt), [3, 6, 7, 7, 8, 9, 10, 11]);
    const spaced = source.replace("c0+=2", "c0 += 2").replace("c0-=1", "c0 -= 1");
    assert.deepEqual(assemble(spaced, deque), bytes);
    for (const delta of ["+=2147483647", "-=2147483648", "=4294967295"]) {
        const edge = source.replace("c0+=2", "c0" + delta);
        assert.equal(disassemble(assemble(edge, deque), deque), edge);
    }
    for (const arg of ["c0+2", "c0-1", "++c0", "c0++", "c0=-1", "c0+=2147483648", "c0-=2147483649", "c0=4294967296"])
        assert.throws(() => assemble(source.replace("c0+=2", arg), deque), AssemblyError);
    for (const [original, replacement] of [
        ["EMPTY u64 m0[4]", "EMPTY u4160 m0[1001]"], ["f0(r0)", "f0(r1)"],
        ["f0(r0)", "f0(r0, r1)"], ["CURSORS(c0)", ""],
        ["CALL f0 ARGS c0-=1", "CALL f0 ARGS c1"], ["CALL f0 ARGS c0", "CALL f1 ARGS c0"], ["  }", ""]
    ]) assert.throws(() => assemble(source.replace(original, replacement), deque), AssemblyError);
    assert.match(disassemble(Buffer.from("0810f0", "hex"), deque), /SUCCESS in routine f0/);
    assert.throws(() => disassemble(Buffer.from("082101025d000080", "hex"), deque), /Truncated/);
});

test("one cursor directory serves routines, indexed reads and batch arguments", () => {
    const source = ["FILL(0) u8 m0[3] CURSORS(c0, c1);", 'FILL(z"") bytes1* m1[2] CURSORS(c2);',
        "ROUTINE f0(r0, r1) RETURNS () {", "  BWRITE m0 c1=2 r1;", "}", "MAIN {", "  BREAD r2 m0 c1+=1;",
        "  BATCH {", "    CALL f0 ARGS c2=0 c0 CLOBBER;", "  }", "}"].join("\n");
    const raw = Buffer.from("0a81500389340262b1a600f80402b240f803025d0006000100ff", "hex");
    assert.deepEqual(Buffer.from(assemble(source)), raw);
    assert.equal(disassemble(raw), source);
    const spaced = source.replace("CURSORS(c0, c1)", "CURSORS ( c0 , c1 )").replace("c1=2", "c1 = 2");
    assert.deepEqual(Buffer.from(assemble(spaced)), raw);
    for (const [before, after] of [
        ["c0, c1", ""], ["c0, c1", "c0, c0"], ["c0, c1", "c0, c2"], ["(c2)", "(c0)"],
        ["m0 c1=2", "m0 c2=2"], ["c1+=1", "c2"], ["c1+=1", "c3"]
    ]) assert.throws(() => assemble(source.replace(before, after)), AssemblyError);
    assert.throws(() => assemble("MAIN { IF b0 { BREAD r0 m0 c0; } }"), /Undeclared cursor/);
    for (const [wire, reason] of [
        ["00b040f80100", /cursor selector/], ["01812001b040f80000", /cursor selector/],
        ["0181200153100500b041f80100", /belongs to m0/], ["01812001b040f8810000", /Nonminimal/],
        ["01812001b040f802", /Truncated/], ["082101025d000100ff", /cursor selector/]
    ]) assert.throws(() => disassemble(Buffer.from(wire, "hex")), reason, wire);
});

test("all 255 cursors fit alongside the full memory allowance", () => {
    const names = Array.from({length:255}, (_, i) => "c" + i).join(", ");
    const source = `EMPTY u8 m0[520000] CURSORS(${names});\nMAIN {\n  BREAD r1 m0 c254;\n  BWRITE m0 c254=0 r1;\n}`;
    const bytes = assemble(source);
    assert.equal(disassemble(bytes), source);
    assert.equal(Buffer.from(bytes.slice(-13)).toString("hex"), "b140f8fd0300b1a600f8fe0300");
    assert.throws(() => assemble(source.replace("520000", "520001")), /520,000/);
    assert.throws(() => assemble(source.replace("c254)", "c254, c255)")), /255 cursors/);
    assert.throws(() => disassemble(Buffer.from("0181804001", "hex")), /255 cursors/);
});

test("reflow preserves complete leaf bytes and maps to each mnemonic", () => {
    const source = `EMPTY u128 m0[35]; ROUTINE f0() RETURNS () {
        READ
           r1 16; PUSH m0 r1; }
      MAIN {REPEAT ( 0 ..= 34 ) { CALL f0 EXEC CLOBBER; }}`;
    const {bytes, sourceLineAt, sourceAt} = assembleWithMap(source);
    assert.deepEqual(Buffer.from(bytes), Buffer.from("091023400110b1605022025c00", "hex"));
    assert.deepEqual(Array.from(bytes, (_, i) => sourceLineAt(i)),
        [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4]);
    const statement = sourceAt(7);
    assert.equal(source.slice(statement.from, statement.to), "PUSH m0 r1;");
    assert.deepEqual(assemble(disassemble(bytes)), bytes);
    assert.throws(() => assemble("MAIN { READ r0 1\nREAD r1 1; }"), /Unexpected operand/);
});

test("routine and register operands use distinct namespaces", () => {
    for (const source of [
        "ROUTINE r0 { MOVE r0 b1; } MAIN {}",
        "ROUTINE f0() RETURNS () { MOVE r0 b1; } MAIN { CALL r0 EXEC CLOBBER; }",
        "ROUTINE f0() RETURNS () { MOVE r0 b1; } MAIN { BATCH { CALL r0 EXEC CLOBBER; } }",
        "MAIN { MOVE f0 b1; }"
    ]) assert.throws(() => assemble(source), AssemblyError);
});

test("calls use the selected alias signature and preserve mixed batches", () => {
    const source = `ROUTINE f0() RETURNS () {
  MOVE r1 r0;
}
ROUTINE f1(r0) RETURNS (r1) = f0;
ROUTINE f2() RETURNS (r0, r1) {
  CALL f0 EXEC CLOBBER;
  BATCH {
    CALL f1 ARGS 0xff CLOBBER;
    CALL f0 EXEC CLOBBER;
  }
}
MAIN {
  CALL f1 ARGS 0x02 RESTORE;
  CALL f2 EXEC RESTORE;
}`;
    const bytes = assemble(source);
    assert.equal(Buffer.from(bytes).toString("hex"), "18300ff102009f01206101005c005d010001ff00ff5e010001025e02");
    assert.equal(disassemble(bytes), source);
    for (const [from, to] of [
        ["f0()", "f0"], ["RETURNS ()", ""], ["f1(r0)", "f1(r1)"], ["(r0, r1)", "(r1, r0)"],
        ["(r0, r1)", "(r0, r0)"], ["(r0, r1)", "(r15)"], [" = f0;", " = f1;"],
        ["EXEC CLOBBER", "EXEC RESTORE"], ["0xff CLOBBER", "0xff RESTORE"],
        ["0xff CLOBBER", "CLOBBER"], ["0xff CLOBBER", "0xff 0x01 CLOBBER"],
        ["EXEC CLOBBER", "ARGS CLOBBER"], ["ARGS 0x02", "EXEC"], ["EXEC RESTORE", "EXEC"],
        ["EXEC RESTORE", "RESTORE"], ["BATCH {", "BATCH(0..=1) {"], ["BATCH {", "BATCH { BATCH {}"]
    ]) assert.throws(() => assemble(source.replace(from, to)), AssemblyError, to);
    for (const suffix of ["5dff", "5d00", "5d01ff", "5eff"])
        assert.throws(() => disassemble(Buffer.from("08205211" + suffix, "hex")));
});

test("routine descriptors require canonical prefix counts and sparse masks", () => {
    const all = Array.from({length:15}, (_, i) => "r" + i).join(", ");
    for (const [parameters, results, descriptor] of [
        ["", "", "20"], [all, "", "2f0f"], ["r0", "r0, r1", "2f21"],
        ["r0, r1", "r0, r2", "2ff20500"], ["", all, "2ff0ff7f"]
    ]) {
        const source = `ROUTINE f0(${parameters}) RETURNS (${results}) { VERIFY b1; } MAIN {}`;
        const wire = assemble(source);
        assert.equal(Buffer.from(wire).toString("hex"), "08" + descriptor + "5211");
        assert.deepEqual(assemble(disassemble(wire)), wire);
    }
    for (const desc of ["2f0e", "2ff00300", "2ff00080", "2ff00000"])
        assert.throws(() => assemble(`RAW! 0x08${desc}5211;`), AssemblyError);
});

test("BATCH fits at full loop depth and CODEBLOCK! includes the terminator", () => {
    const source = `ROUTINE f0() RETURNS () { MOVE r0 i; } MAIN {
        REPEAT(0..=1) { REPEAT(0..=1) { REPEAT(0..=1) { REPEAT(0..=1) {
            CODEBLOCK! @batch { BATCH { CALL f0 EXEC CLOBBER; } }
        } } } }
        SLICE BYTES r1 PROGRAM @batch;
    }`;
    const wire = assemble(source);
    assert.deepEqual([...wire.slice(-7)], [0x5d, 0, 255, 0x31, 0x8f, 17, 3]);
    assert.deepEqual(assemble(disassemble(wire)), wire);
});

test("four memory declarations preserve bank order and the wire width flags", () => {
    const source = ["EMPTY u8 m0[1];", "EMPTY bytes2* m1[2];", "FILL(0) u16 m2[3];",
        'FILL(z"") bytes2* m3[2];', "MAIN {", "  BWRITE m2 1 r0;", "}"].join("\n");
    const raw = Buffer.from("0401018a04028210038a1402b0a60201", "hex");
    assert.deepEqual(Buffer.from(assemble(source, deque)), raw);
    assert.equal(disassemble(raw, deque), source);
    const spaced = source.replace('FILL(z"") bytes2* m3[2]', 'FILL ( z"" ) bytes2* m3 [ 2 ]');
    assert.deepEqual(Buffer.from(assemble(spaced, deque)), raw);
    for (const declaration of ["EMPTY u7 m0[1];", "EMPTY bytes0* m0[1];", "EMPTY u8 m0[0];",
        "FILL(1) u8 m0[1];", 'FILL(z"") u8 m0[1];', "FILL(0) bytes1* m0[1];"]) {
        assert.throws(() => assemble(declaration + " MAIN {}", deque), AssemblyError);
    }
});

test("packed controls and variable fields use the canonical short encodings", () => {
    for (const [body, hex] of [
        ["LOADCURVE secp256k1; VERIFY r2;", "5500005202"],
        ["IF r1 { TIMELOCK REL_BLOCKS b2; }", "530102005712"],
        ["CONST r0 0xab; HASH r1 32 r0; VERIFY_EQUAL r1 0x1234;", "2001ab113f00c1821234"],
        ["HASH r0 1 r0 r1 r2 r3 r4 r5 r6;", "10e000010203040506"],
        ["HASH r0 1 r0 r1 r2 r3 r4 r5 r6 r7;", "1000080001020304050607"],
        ["VERIFY_EQUAL r0 0x" + "ab".repeat(126) + ";", "c0fe" + "ab".repeat(126)],
        ["VERIFY_EQUAL r0 0x" + "ab".repeat(127) + ";", "c0ff7f" + "ab".repeat(127)]
    ]) {
        const wire = assemble("MAIN { " + body + " }");
        assert.equal(Buffer.from(wire).toString("hex"), "00" + hex);
        assert.deepEqual(assemble(disassemble(wire)), wire);
    }
    for (const hex of ["00101f078005", "00c0ff0100", "3f01"])
        assert.throws(() => disassemble(Buffer.from(hex, "hex")), /Nonminimal/);
});

test("extended counts and high routine IDs use one byte after the contribution", () => {
    const routines = ["ROUTINE f0() RETURNS () { VERIFY b1; }"];
    for (let i = 1; i <= 128; ++i) routines.push(`ROUTINE f${i}() RETURNS () = f${i-1};`);
    const wire = assemble(`BUDGET 128CU; ${routines.join(" ")} MAIN { CALL f128 EXEC CLOBBER; }`);
    assert.deepEqual([...wire.slice(0, 5)], [0xbf, 128, 1, 129, 32]);
    assert.deepEqual([...wire.slice(-2)], [0x5c, 128]);
    assert.deepEqual(assemble(disassemble(wire)), wire);
});

test("packed slice selectors, padding and program ranges round-trip", () => {
    for (const [instruction, hex] of [
        ["SLICE BYTES r2 r0 4 2", "32800402"],
        ["SLICE BITS r2 r0 4 2 PAD 8", "32300402"],
        ["SLICE BITS r2 r14 63 1 PAD 8", "323fef"],
        ["SLICE BITS r2 r14 64 1 PAD 8", "323e4001"],
        ["SLICE BITS r2 r14 0 56 PAD 8", "327fe8"],
        ["SLICE BITS r2 r14 0 57", "320e0039"],
        ["SLICE BYTES r2 z256 0 1", "b200a1000101"],
        ["SLICE BYTES r2 r1 0 4 PAD 6", "b20081000406"],
        ["SLICE BYTES r0 PROGRAM 0 5", "308f0005"],
        ["SLICE BYTES r0 PROGRAM 256 520", "b01600040208"],
        ["SLICE BYTES r0 PROGRAM 4194303 520", "b016fffffe08"],
        ["SIZE r0 PROGRAM", "d0ef0f"],
        ['JOIN r0 z"" b0 z2 z12 z32 z128 z256', "6007201022292c2f21"]
    ]) {
        const source = `MAIN {\n  ${instruction};\n}`;
        const wire = assemble(source);
        assert.equal(Buffer.from(wire).toString("hex"), "00" + hex);
        assert.equal(disassemble(wire), source);
    }
    for (const hex of ["0030900002", "0030300001", "00b00080000404", "00b01600000005"])
        assert.throws(() => disassemble(Buffer.from(hex, "hex")), /Nonminimal/);
    for (const operand of ["z0", "z1", "z15"])
        assert.throws(() => assemble(`MAIN { VERIFY ${operand}; }`), /zero vector/);
});

test("extension forms round-trip with distinct counted and ALL trims", () => {
    for (const [source, wire] of [
        ["TRIM m0 ALL;", "5f80"],
        ["TRIM m0 b0 b0;", "5f001010"],
        ["TRIM m0 r0 r1;", "5f000001"],
        ["LOADPATH m0 b0;", "cf0010"],
        ["PATH TAPBRANCH r3 m0[0] m0 r1;", "b332400001"],
        ["TXGET r0 INPUT_COUNT;", "d042"],
        ["TXGET push(m0) INPUT_LEAFHASH b0;", "df4610"],
        ["TXGET r0 OUTPUT_SCRIPT r1;", "d04c01"],
        ["TXGET r0 SPENDING_TOTAL;", "d04d"],
        ["TXGET r1 TX_FEE;", "d14e"],
        ["SPECSTR r0 SHA256IV;", "d038"],
        ["SPECSTR r0 TapBranchMidstate;", "d03a"],
        ["SPECSTR r1 RegisterScript/BIP340SCHNORR/expandMidstate;", "d13e"]
    ]) {
        assert.equal(encode(source), wire);
        assert.equal(decode(wire), source);
    }
    const banks = Array.from({length:64}, (_, i) => `EMPTY u8 m${i}[1];`).join("\n");
    const last = assemble(banks + " MAIN { TRIM m63 ALL; VERIFY b1; }");
    assert.deepEqual([...last.slice(-4)], [0x5f, 0xbf, 0x52, 0x11]);
    assert.deepEqual(assemble(disassemble(last)), last);
});

test("SHA256STREAM encodes mode, width and framing at the selector count boundaries", () => {
    for (const [source, wire] of [
        ["SHA256STREAM UPDATE push(m0) r0;", "1f000100"],
        ["SHA256STREAM UPDATE r0 IV FRAMED;", "1000c120"],
        ["SHA256STREAM FINALIZE r2 32 m0[2] b4 pop(m0):2;", "121f03c21481"],
        ["SHA256STREAM FINALIZE r1 16 IV FRAMED r2 r3;", "110f820203"],
        ["SHA256STREAM FINALIZE r1 1 r0 FRAMED r1 r2 r3 r4 r5;", "1100c6800102030405"],
        ["SHA256STREAM UPDATE r1 IV r1 r2 r3 r4 r5 r6;", "1100072006010203040506"],
        ["SHA256STREAM FINALIZE r1 16 r0 FRAMED r1 r2 r3 r4 r5 r6;", "110fc78006010203040506"],
        ["SHA256STREAM FINALIZE r1 16 IV FRAMED" + " b0".repeat(64) + ";", "110fc0" + "10".repeat(64)],
        ['JOIN r3 FRAMED z"" pop(m0):2;', "63822081"]
    ]) {
        assert.equal(encode(source), wire);
        assert.equal(decode(wire), source);
    }
    assert.equal(encode("SHA256STREAM FINALIZE r1 16 IV r2 r3;"), encode("HASH r1 16 r2 r3;"));
    assert.equal(encode('SHA256STREAM UPDATE r1 z"";'), encode("SHA256STREAM UPDATE r1 IV;"));
    for (const wire of ["101f0100", "100001a0", "101fc1a0", "1000c8", "1000c72005"])
        assert.throws(() => encode(`IF b0 { RAW! 0x${wire}; }`), /Nonzero|Nonminimal|Invalid stream/);
});

test("CHAIN can read a witness state and start at byte i of a named register", () => {
    for (const id of [0, 14]) {
        const body = `CHAIN push(m0) witness r${id}[i] 15 4:16 r11 i;`;
        const source = `MAIN {\n  REPEAT(0..=34) {\n    ${body}\n  }\n}`;
        const bytes = assemble(source);
        assert.deepEqual([...bytes], [0, 0x50, 34, 7, 0xef, 0xaf, 0x31 + id, 15, 0x6f, 11, 48]);
        assert.equal(disassemble(bytes), source);
        assert.throws(() => encode(body), /REPEAT/);
        assert.throws(() => decode(Buffer.from(bytes.slice(4)).toString("hex")), /REPEAT/);
    }
    for (const bad of ["CHAIN r0 r1[i] b0 1 1:1", "CHAIN r0 r1 r15[i] 1 1:1",
        "CHAIN r0 r1 r2[i] 1 1:1 r3[i]", "HASH r2 32 r0[i]"])
        assert.throws(() => encode(`REPEAT(0..=1) { ${bad}; }`), AssemblyError);
});

test("CHAIN and PATH use the short forms only where all operands fit", () => {
    for (const [source, wire] of [
        ["CHAIN r0 witness b0 1 1:16;", "e08f10010f"],
        ["CHAIN r0 r1 b0 1 1:16 r1 r2 r3 r4 r5 r6;", "e0e110010f010203040506"],
        ["CHAIN r0 r1 b0 1 1:16 r1 r2 r3 r4 r5 r6 r7;", "e00110010f0701020304050607"],
        ["PATH r0 b2 r14 leaf:2 1:16 witness;", "7092ef820f"],
        ["PATH r0 b2 b0 node:2 1:16 r14;", "701210020f0e"],
    ]) {
        assert.equal(encode(source), wire);
        assert.equal(decode(wire), source);
    }
    for (const wire of ["e00110010f00", "e0ff10010f00", "70120e820fff"])
        assert.throws(() => decode(wire), /Nonminimal/);
});

test("extension scans distinguish unknown fields, invalid operands and truncation", () => {
    for (const body of ["TRIM m0 ALL b0", "TRIM m0 b1", "LOADPATH m1 b0", "PATH TAPBRANCH push(m0) r0 m0 b1",
        "TXGET r0 INPUT_COUNT b0", "TXGET r0 INPUT_SEQUENCE", "TXGET r1 UNKNOWN",
        "TXGET r0 SPENDING_TOTAL b0", "TXGET r1 TX_FEE r0",
        "SHA256STREAM FINISH r0 r1", "SHA256STREAM UPDATE r0 r1 pop(m0):64 b0",
        "SHA256STREAM FINALIZE r0 r1", "SHA256STREAM FINALIZE r0 0 IV", "SHA256STREAM FINALIZE r0 33 IV",
        "JOIN r0 r1 FRAMED", "SHA256STREAM UPDATE r0 IV FRAMED FRAMED"])
        assert.throws(() => encode(body + ";"), AssemblyError);
    for (const wire of ["5f", "5f0010", "cf00", "d0", "d046", "d05f", "54", "5401", "101f01", "10000720", "101f8200", "6081", "b0320000"])
        assert.throws(() => encode(`IF b0 { RAW! 0x${wire}; }`), /Truncated/);
    for (const wire of ["d04f", "d037", "d03f", "b030", "b031", "20ff"]) {
        assert.match(decode(wire), /SUCCESS/);
        assert.throws(() => encode(`IF b0 { RAW! 0x${wire}; }`), /SUCCESS/);
    }
    for (const wire of ["5fc0", "5f401010", "cf8010", "bf32000010"])
        assert.throws(() => decode(wire), /region ID|named register/);
});

test("SPECSTR packs named constants and checks reserved tags", () => {
    const names = ["TapLeaf", "TapBranch", "TapSighash", "TapTweak", "BIP0340/challenge",
        "RegisterScript/BIP340SCHNORR/expand", "SLH128sPurePrefix"];
    for (const [id, name] of names.entries()) {
        const wire = Uint8Array.of(0, 0xdb, 0x30 + id);
        assert.deepEqual(assemble(`MAIN { SPECSTR r11 ${id}; }`), wire);
        assert.deepEqual(assemble(`MAIN { SPECSTR r11 ${name}; }`), wire);
        assert.equal(disassemble(wire), `MAIN {\n  SPECSTR r11 ${name};\n}`);
    }
    for (const id of [7, 23]) assert.throws(() => encode(`SPECSTR r0 ${id};`), /SUCCESS/);
    for (const id of [8, 15, 24]) assert.throws(() => encode(`SPECSTR r0 ${id};`), AssemblyError);
    assert.match(disassemble(Uint8Array.of(0, 0x20, 255)), /SUCCESS/);
});

test("packed digit counts, reduction flags and product destinations round-trip", () => {
    for (const [body, hex] of [
        ["DIGITS r0 r1 255 8 64", "9003ffff"],
        ["DIGITS r0 r14 0 8 64", "907fff"],
        ["REDUCE L1 r0 r12 15 2", "a08c79"],
        ["REDUCE L1 r0 r12 31 8", "a08cff"],
        ["REDUCE L1 r0 r12 32 1", "a00c2000"],
        ["REDUCE L0 r0 r12 b15 1", "a00c1f88"],
        ["REDUCE L2SQ r0 r1 255 4", "a001ff13"],
        ["REDUCE LINF r0 r1 r2 1", "a0010298"],
        ["REDUCE DOT r0 r1 r2 8", "a00102a7"],
        ["REDUCE HAMMING r0 r1 0 2", "a0010029"],
        ["MUL r0 r1 b1 b2", "b0b11112"],
        ["MULADD r0 r1 b1 b2 r2 r3", "b00c0111120203"],
        ["ACC r0 r1 b1 b2", "b00c0111120001"]
    ]) {
        const wire = assemble(`MAIN { ${body}; }`);
        assert.equal(Buffer.from(wire).toString("hex"), "00" + hex);
        const text = disassemble(wire);
        assert.doesNotMatch(text, /RAW!/);
        assert.deepEqual(assemble(text), wire);
    }
    assert.match(disassemble(Buffer.from("00a0000030", "hex")), /SUCCESS/);
    assert.throws(() => disassemble(Buffer.from("00a00000", "hex")), /Truncated/);
    assert.throws(() => disassemble(Buffer.from("009062", "hex")), /Truncated/);
    for (const body of ["DIGITS r0 r1 0 1 65", "REDUCE L1 r0 r1 0 9", "SUM_ABS r0 r1 0 1",
        "ACC push(m0) r1 r2 r3"])
        assert.throws(() => assemble(`MAIN { ${body}; }`), AssemblyError);
});

test("JOIN_BITS bounds the shift and output width in assembly", () => {
    const join = fields => assemble(`MAIN { JOIN_BITS r0 b0 b0 ${fields}; }`);
    assert.deepEqual([...join("0 1")], [0, 0x40, 0x10, 0x10, 0]);
    assert.deepEqual([...join("64 8")], [0, 0x40, 0x90, 0x90, 0xc0]);
    for (const fields of ["65 8", "0 0", "0 9"]) assert.throws(() => join(fields), AssemblyError);
});

test("front insertion shares the extended PUSH opcode", () => {
    const regions = Array.from({length:64}, (_, i) => `EMPTY u8 m${i}[1];`).join(" ");
    for (const id of [0, 15, 16, 63]) {
        const bytes = assemble(`${regions} MAIN { PUSHFRONT m${id} r2; }`);
        assert.deepEqual([...bytes.slice(-3)], [0xb2, 0xa2, 64 + id]);
        assert.deepEqual(assemble(disassemble(bytes)), bytes);
    }
    assert.throws(() => disassemble(Uint8Array.of(0, 0xb2, 0xa2, 128)), /region ID exceeds 63/);
});

test("direct and inline memory operands require a region in the active layout", () => {
    for (const body of ["COUNT r0 m1", "BREAD r1 long:m1 0", "BWRITE m1 0 r0", "MOVE r0 m1[0]"])
        assert.throws(() => assemble(`MAIN { ${body}; }`), /Undeclared memory region m1/);
    const regions = Array.from({length:18}, (_, i) => `EMPTY u8 m${i}[1];`).join(" ");
    const bytes = assemble(`${regions} MAIN { BREAD r2 m17 long:330; }`);
    assert.deepEqual([...bytes.slice(-6)], [0xb2, 0xa0, 17, 0xff, 0xca, 2]);
    assert.deepEqual(assemble(disassemble(bytes)), bytes);
    assert.throws(() => assemble(`${regions} ROUTINE f0() RETURNS () { PUSH m18 r1; } MAIN {}`),
        /Undeclared memory region m18/);
});

test("memory identifiers are distinct from byte constants", () => {
    for (const body of ["PUSH b0 r1", "MOVE r1 m0", "PUSHFRONT m64 r1"]) {
        assert.throws(() => assemble(`MAIN { ${body}; }`), AssemblyError);
    }
});

test("published program labels resolve inside skipped blocks", async () => {
    const draft = await readFile(new URL("../../register-script.md", import.meta.url), "utf8");
    const examples = Array.from(draft.matchAll(/^```text\n([\s\S]*?)^```/gm), m => m[1])
        .filter(body => /\bMAIN\s*\{/.test(body));
    assert.ok(examples.some(body => body.includes("AS @text")));
    assert.ok(examples.some(body => body.includes("DATA! @fragment")));
    assert.ok(examples.some(body => body.includes("DEADCODE! @check")));
    for (const source of examples) {
        const bytes = assemble(source);
        assert.deepEqual(assemble(disassemble(bytes)), bytes);
        if (source.includes("AS @text"))
            assert.equal(Buffer.from(bytes).toString("hex"), "00532005002003616263318f0703c183616263");
    }
});

test("DATA! labels only the opaque payload and maps the expansion to one statement", () => {
    const source = `MAIN {
  SLICE BYTES r1 PROGRAM @part;
  DATA! @part 0xf05211;
  VERIFY_EQUAL r1 0xf05211;
}`;
    const {bytes, sourceAt} = assembleWithMap(source);
    assert.equal(Buffer.from(bytes).toString("hex"), "00318f0b03532005002003f05211c183f05211");
    assert.deepEqual(bytes, assemble(source.replace("DATA! @part 0xf05211;", 'IF z"" { CONST r0 0xf05211 AS @part; }')));
    for (const offset of [5, 9, 11, 13]) {
        const statement = sourceAt(offset);
        assert.equal(source.slice(statement.from, statement.to), "DATA! @part 0xf05211;");
    }
    assert.equal(sourceAt(14).line, 4);
    assert.throws(() => assemble('MAIN { IF z"" { RAW! 0xf0; } }'), /SUCCESS/);
    assert.deepEqual(assemble("MAIN { DATA! @empty 0x; }"), assemble('MAIN { IF z"" { CONST r0 0x; } }'));
});

test("DATA! can exceed one value and round-trips through chunked PROGRAM slices", () => {
    const payload = "f0".repeat(520) + "ff";
    const src = `ROUTINE f0() RETURNS () { DATA! @body 0x${payload}; }
MAIN {
  SLICE BYTES r1 PROGRAM @body[..520];
  SLICE BYTES r2 PROGRAM @body[520..];
}`;
    const bytes = assemble(src);
    const text = disassemble(bytes);
    assert.match(text, /PROGRAM @data_1\[0\.\.520\];/);
    assert.match(text, /PROGRAM @data_1\[520\.\.521\];/);
    assert.deepEqual(assemble(text), bytes);
    assert.throws(() => assemble(src.replace("@body[..520]", "@body")), /520/);
    assert.throws(() => assemble(`ROUTINE f0(r0) RETURNS () { VERIFY b1; }
        MAIN { CALL f0 ARGS 0x${payload} CLOBBER; }`), /520/);
});

test("DEADCODE! assembles instructions inside DATA! and preserves their source positions", () => {
    const block = `DEADCODE! @check {
    READ r1 1;
    VERIFY_EQUAL r1 0xbb;
  }`;
    const source = `MAIN {
  SLICE BYTES r2 PROGRAM @check;
  ${block}
}`;
    const {bytes, sourceLineAt} = assembleWithMap(source);
    assert.deepEqual(bytes, assemble(source.replace(block, "DATA! @check 0x0101c181bb;")));
    assert.deepEqual([5, 10, 11, 13].map(sourceLineAt), [3, 3, 4, 5]);
    const text = disassemble(bytes);
    assert.match(text, /PROGRAM @data_1;\n  DATA! @data_1 0x0101c181bb;/);
    assert.deepEqual(assemble(text), bytes);
});

test("DEADCODE! uses the surrounding layout and checks code before embedding it", () => {
    const source = `ROUTINE f0() RETURNS () { VERIFY b1; }
MAIN {
  DEADCODE! @body { CALL f0 EXEC CLOBBER; SLICE BYTES r1 PROGRAM @late; }
  CONST r0 0x${"ab".repeat(255)};
  CONST r2 0xff AS @late;
  SLICE BYTES r3 PROGRAM @body;
}`;
    const bytes = assemble(source);
    const text = disassemble(bytes);
    assert.match(text, /DATA! @data_1 0x5c00/);
    assert.deepEqual(assemble(text), bytes);
    for (const body of ["DEADCODE! @a {}", "DEADCODE! @a { RAW! 0xf0; }",
        "DEADCODE! @a { RAW! 0x53; }", "DEADCODE! @a { DATA! @a 0x; }",
        "DEADCODE! @a { VERIFY b1; } ELSE {}", "BATCH { DEADCODE! @a { VERIFY b1; } }"])
        assert.throws(() => assemble(`MAIN { ${body} }`), AssemblyError);
    assert.throws(() => assemble("ROUTINE f0() RETURNS () { DEADCODE! @a { CALL f0 EXEC CLOBBER; } } MAIN {}"), /SUCCESS/);
});

test("only the exact skipped literal wrapper disassembles as DATA!", () => {
    for (const body of ['IF z"" { CONST r1 0x01; }', 'IF z"" { SPECSTR r0 0; }',
        'IF b1 { CONST r0 0x; }', 'IF z"" { CONST r0 0x; VERIFY b1; }',
        'IF z"" { CONST r0 0x; } ELSE { VERIFY b1; }']) {
        const bytes = assemble(`MAIN { ${body} }`);
        const text = disassemble(bytes);
        assert.doesNotMatch(text, /DATA!/);
        assert.deepEqual(assemble(text), bytes);
    }
    const bytes = assemble('MAIN { DATA! @x 0x; IF z"" { CONST r0 0xf0; } }');
    assert.equal(disassemble(bytes), "MAIN {\n  DATA! @data_1 0x;\n  DATA! @data_2 0xf0;\n}");
});

test("embedded previews preserve exact bytes and leave opaque payloads alone", () => {
    const source = "MAIN { DATA! @check 0x0101c181bb; DATA! @raw 0xf05211; }";
    const {bytes, embedded} = assembleWithMap(source);
    const view = embedded[0].asCode();
    assert.equal(view, "DEADCODE! @check {\n  READ r1 1;\n  VERIFY_EQUAL r1 0xbb;\n}");
    assert.deepEqual(assemble(source.replace("DATA! @check 0x0101c181bb;", view)), bytes);
    assert.equal(embedded[1].asCode(), null);
    assert.deepEqual(bytes, assemble(source));
    // Empty, truncated, SUCCESS markers, undeclared bank and missing loop ordinal.
    for (const data of ["", "53", "5a", "5b80", "b061", "b01530"])
        assert.equal(assembleWithMap(`MAIN { DATA! @raw 0x${data}; }`).embedded[0].asCode(), null);
});

test("previews honor enclosing calls, cursors, loop ordinals and numeric offsets", () => {
    const source = `EMPTY u64 m0[2] CURSORS(c0);
ROUTINE f0(r0) RETURNS () { VERIFY r0; }
MAIN {
  REPEAT(0..=1) {
    DEADCODE! @part {
      MOVE r1 i;
      CALL f0 ARGS c0+=1 RESTORE;
      SLICE BYTES r2 PROGRAM @part[..1];
    }
  }
}`;
    const {bytes, embedded} = assembleWithMap(source);
    const [{start, asCode}] = embedded;
    const view = asCode();
    assert.ok(view.includes("CALL f0 ARGS c0+=1 RESTORE;"));
    assert.ok(view.includes(`SLICE BYTES r2 PROGRAM ${start} 1;`));
    assert.deepEqual(assemble(source.replace(/DEADCODE![^}]+}/, view)), bytes);
    const call = "DATA! @call 0x5c00;";
    const contexts = assembleWithMap(`ROUTINE f0() RETURNS () { ${call} } MAIN { ${call.replace("@call", "@other")} }`);
    assert.equal(contexts.embedded[0].asCode(), null);
    assert.match(contexts.embedded[1].asCode(), /CALL f0 EXEC CLOBBER;/);
});

test("DATA! follows label, conditional depth and enclosing body limits", () => {
    for (const body of ["DATA! @a;", "DATA! a 0x;", "DATA! @a 0xf;", "DATA! @a 0x 0x;",
        "DATA! @a 0x; CONST r0 0x AS @a;", "BATCH { DATA! @a 0x; }",
        `REPEAT(0..=0) { DATA! @a 0x${"00".repeat(250)}; }`])
        assert.throws(() => assemble(`MAIN { ${body} }`), AssemblyError);
    const nested = n => 'MAIN { ' + 'IF b1 { '.repeat(n) + 'DATA! @a 0x;' + ' }'.repeat(n + 1);
    assert.doesNotThrow(() => assemble(nested(31)));
    assert.throws(() => assemble(nested(32)), /32 IF/);
});

test("a successor can expose DATA! as code without moving the payload", () => {
    const embedded = assemble("MAIN { DATA! @part 0x21012a; }");
    const active = assemble('MAIN { IF z"" { CONST r0 0x; } ELSE { CONST r1 0x2a; } }');
    assert.equal(Buffer.from(embedded).toString("hex"), "0053200500200321012a");
    assert.equal(Buffer.from(active).toString("hex"), "0053200203200021012a");

    // The original arm grows to a three- or five-byte length before the literal does.
    for (const [size, skip] of [[250, 0], [252, 2], [254, 2], [65530, 2], [65532, 4], [65536, 4]]) {
        const payload = "5211".repeat(size / 2); // VERIFY b1
        const data = assemble(`MAIN { DATA! @part 0x${payload}; }`);
        const next = assemble(`MAIN { IF z"" { CONST r0 0x${"00".repeat(skip)}; } ELSE { RAW! 0x${payload}; } }`);
        assert.equal(data.length, next.length);
        assert.deepEqual(next.subarray(-size), data.subarray(-size));
    }
});

test("widening a forward reference can move another payload past 255", () => {
    const source = `MAIN {
  SLICE BYTES r0 PROGRAM @End 1;
  SLICE BYTES r1 PROGRAM @end 1;
  CONST r2 0x${"00".repeat(242)};
  CONST r3 0x11 AS @end;
  CONST r4 0x22 AS @End;
}`;
    // The first layout puts @end at 255 and @End at 258.
    const mapped = assembleWithMap(source);
    assert.deepEqual(mapped.bytes, assemble(source.replace("@End", "262").replace("@end", "259")
        .replaceAll(/ AS @\w+/g, "")));
    assert.equal(mapped.sourceLineAt(259), 5);
    assert.equal(mapped.sourceLineAt(262), 6);
    assert.equal(mapped.bytes[259], 0x11);
    assert.equal(mapped.bytes[262], 0x22);
    const text = disassemble(mapped.bytes);
    assert.match(text, /CONST r4 0x22 AS @label_1;/);
    assert.deepEqual(assemble(text), mapped.bytes);
});

test("label offsets include the final routine directory and literal length", () => {
    const source = `ROUTINE f0() RETURNS () { CONST r0 0x${"ab".repeat(253)} AS @bytes; }
MAIN { SLICE BYTES r1 PROGRAM @bytes 253; }`;
    assert.deepEqual(assemble(source), assemble(source.replace(" AS @bytes", "").replace("@bytes", "7")));
    for (const invalid of [
        "MAIN { SLICE BYTES r0 PROGRAM @absent 1; }",
        "MAIN { CONST r0 0x AS @1bad; }",
        "ROUTINE f0() RETURNS () { CONST r0 0x AS @a; } MAIN { CONST r1 0x AS @a; }",
    ]) assert.throws(() => assemble(invalid), AssemblyError);
});

test("disassembly shares a payload label across partial and indexed reads", () => {
    const program = assemble(`ROUTINE f0() RETURNS () { CONST r0 0xabcdef AS @word; }
MAIN {
  SLICE BYTES r0 PROGRAM @word 2;
  REPEAT(0..=1) { SLICE BYTES[i] r1 PROGRAM @word 1; }
  SLICE BYTES r2 PROGRAM 5 1;
  SLICE BYTES r3 PROGRAM @more 1;
  IF z"" { CONST r4 0x42 AS @more; CONST r5 0x42 AS @unused; }
}`);
    const source = disassemble(program);
    assert.match(source, /CONST r0 0xabcdef AS @label_1;/);
    assert.match(source, /PROGRAM @label_1\[0\.\.2\];/);
    assert.match(source, /PROGRAM @label_1\[0\.\.1\];/);
    assert.match(source, /PROGRAM @label_1\[1\.\.2\];/);
    assert.match(source, /PROGRAM @label_2;/);
    assert.match(source, /CONST r4 0x42 AS @label_2;/);
    assert.match(source, /CONST r5 0x42;/);
    assert.deepEqual(assemble(source), program);
});

test("a numeric forward reference may be the only byte-preserving spelling", () => {
    // A short slice would move the payload back to byte 254.
    const wire = assemble(`MAIN {
  SLICE BYTES r0 PROGRAM 256 1;
  CONST r1 0x${"00".repeat(245)};
  CONST r2 0xab;
}`);
    assert.equal(wire[256], 0xab);
    const source = disassemble(wire);
    assert.match(source, /PROGRAM 256 1;/);
    assert.deepEqual(assemble(source), wire);
});

test("nested code blocks name encoded statements while the debugger maps their instructions", () => {
    const source = `ROUTINE f0() RETURNS () {
  CODEBLOCK! @outer {
    CODEBLOCK! @head { READ r0 1; }
    IF b1 { CONST r0 0x010203 AS @data; } ELSE { READ r1 2; }
  }
}
MAIN {
  SLICE BYTES r0 PROGRAM @outer;
  SLICE BYTES r1 PROGRAM @head[1..];
  SLICE BYTES r2 PROGRAM @data[0 .. 2];
  SLICE BYTES r3 PROGRAM @head.end @head.length;
  SLICE BYTES r4 PROGRAM 0 @outer.start;
  SLICE BYTES r5 PROGRAM @data;
}`;
    const mapped = assembleWithMap(source);
    assert.deepEqual(mapped.bytes, assemble(`ROUTINE f0() RETURNS () {
      READ r0 1; IF b1 { CONST r0 0x010203; } ELSE { READ r1 2; }
    } MAIN {
      SLICE BYTES r0 PROGRAM 3 13;
      SLICE BYTES r1 PROGRAM 4 1;
      SLICE BYTES r2 PROGRAM 11 2;
      SLICE BYTES r3 PROGRAM 5 2;
      SLICE BYTES r4 PROGRAM 0 3;
      SLICE BYTES r5 PROGRAM 11 3;
    }`));
    for (const [offset, line, text] of [[3, 3, "READ r0 1;"], [12, 4, "CONST r0 0x010203 AS @data;"],
        [16, 8, "SLICE BYTES r0 PROGRAM @outer;"]]) {
        const statement = mapped.sourceAt(offset);
        assert.equal(statement.line, line);
        assert.equal(source.slice(statement.from, statement.to), text);
    }
});

test("large code blocks can be read in bounded pieces across instructions", () => {
    const data = "ab".repeat(520);
    const bytes = assemble(`MAIN {
      SLICE BYTES r1 PROGRAM @large[..520];
      SLICE BYTES r2 PROGRAM @large[520..];
      CODEBLOCK! @large { CONST r0 0x${data}; }
    }`);
    assert.deepEqual(bytes, assemble(`MAIN {
      SLICE BYTES r1 PROGRAM 13 520;
      SLICE BYTES r2 PROGRAM 533 4;
      CONST r0 0x${data};
    }`));
    const source = disassemble(bytes);
    assert.match(source, /CODEBLOCK! @label_1/);
    assert.match(source, /PROGRAM @label_1\[0\.\.520\];/);
    assert.match(source, /PROGRAM @label_1\[520\.\.524\];/);
    assert.deepEqual(assemble(source), bytes);
});

test("inferred widths converge even when a slice includes itself and grows the directory", () => {
    const fill = "ab";
    // The initially four-byte reference grows f0 from 7 to 9 bytes.
    // Its wider directory moves @all by one and the reference adds two bytes to @all.
    const bytes = assemble(`ROUTINE f0() RETURNS () {
      ASSERT! @all.start == 3;
      ASSERT! @all.length == 9;
      ASSERT! @late.start == 12;
      CODEBLOCK! @all { SLICE BYTES r0 PROGRAM @late; CONST r0 0x${fill}; }
    } MAIN {
      CODEBLOCK! @late { CONST r1 0x${"cd".repeat(254)}; }
      SLICE BYTES r2 PROGRAM @all;
    }`);
    assert.deepEqual(bytes, assemble(`ROUTINE f0() RETURNS () {
      SLICE BYTES r0 PROGRAM 12 258; CONST r0 0x${fill};
    } MAIN { CONST r1 0x${"cd".repeat(254)}; SLICE BYTES r2 PROGRAM 3 9; }`));
    assert.deepEqual(assemble("MAIN { CODEBLOCK! @self { SLICE BYTES r0 PROGRAM @self; } }"),
        Uint8Array.of(0, 0x30, 0x8f, 1, 4));
});

test("code block definitions and relative slices reject ambiguous or invalid spans", () => {
    for (const statement of [
        "CODEBLOCK! @a {}", "CODEBLOCK! @bad-name { READ r0 1; }", "CODEBLOCK! @a { RAW! 0x; }",
        "CODEBLOCK! @a { CONST r0 0x12 AS @a; }", "CODEBLOCK! @a { CODEBLOCK! @a { READ r0 1; } }",
        "SLICE BYTES r0 PROGRAM @missing;", "BATCH { CODEBLOCK! @a { CALL f0 EXEC CLOBBER; } }",
        "CODEBLOCK! @big { CONST r0 0x" + "ab".repeat(520) + "; } SLICE BYTES r1 PROGRAM @big;"
    ]) assert.throws(() => assemble(`MAIN { ${statement} }`), AssemblyError);
    for (const expression of ["@a[1..1]", "@a[2..1]", "@a[1..3]", "@a[1..2] 1", "@a[1]",
        "@a[-1..]", "@a 3", "@a.start", "@a.size 1", "@a @missing.length", "@a 1 PAD 1"])
        assert.throws(() => assemble(`MAIN { CODEBLOCK! @a { READ r0 1; }\nSLICE BYTES r1 PROGRAM ${expression}; }`),
            error => error instanceof AssemblyError && error.line === 2);
});

test("overlapping program reads share a block of complete statements", () => {
    const bytes = assemble(`MAIN {
  READ r0 1;
  READ r1 2;
  READ r2 3;
  SLICE BYTES r3 PROGRAM 1 4;
  SLICE BYTES r4 PROGRAM 4 3;
  SLICE BYTES r5 PROGRAM 1 6;
}`);
    const source = disassemble(bytes);
    assert.equal(source, `MAIN {
  CODEBLOCK! @label_1 {
    READ r0 1;
    READ r1 2;
    READ r2 3;
  }
  SLICE BYTES r3 PROGRAM @label_1[0..4];
  SLICE BYTES r4 PROGRAM @label_1[3..6];
  SLICE BYTES r5 PROGRAM @label_1;
}`);
    assert.deepEqual(assemble(source), bytes);
});

test("disassembly wraps the entire IF for a read spanning both arms", () => {
    const source = `MAIN {
  CODEBLOCK! @label_2 {
    IF b1 {
      CODEBLOCK! @label_1 {
        READ r0 32;
      }
    } ELSE {
      HASH r1 32 r0;
    }
  }
  SLICE BYTES r1 PROGRAM @label_1;
  SLICE BYTES r2 PROGRAM @label_2[5..8];
}`;
    assert.equal(disassemble(assemble(source)), source);
});

test("the directory, cross-body reads and out-of-bounds reads stay numeric", () => {
    const source = `ROUTINE f0() RETURNS () {
  READ r0 1;
}
MAIN {
  SLICE BYTES r1 PROGRAM 1 2;
  SLICE BYTES r2 PROGRAM 3 2;
  SLICE BYTES r3 PROGRAM 15 2;
}`;
    assert.equal(disassemble(assemble(source)), source);
});

test("a wide slice including itself can force its own length over 255", () => {
    const bytes = assemble(`MAIN {
      SLICE BYTES r0 PROGRAM 1 256;
      CONST r0 0x${"42".repeat(248)};
    }`);
    const source = disassemble(bytes);
    assert.match(source, /PROGRAM 1 256;/);
    assert.deepEqual(assemble(source), bytes);
});

test("a read inside a wide slice survives a shorter candidate losing the target byte", () => {
    // Label resolution would put the payload at 254 and shorten the
    // first SLICE to four bytes, removing its sixth byte from the block.
    const bytes = assemble(`MAIN {
      SLICE BYTES r0 PROGRAM 256 1;
      SLICE BYTES r1 PROGRAM 6 1;
      CONST r2 0x${"00".repeat(241)};
      CONST r3 0x12;
    }`);
    const source = disassemble(bytes);
    assert.match(source, /PROGRAM 6 1;/);
    assert.deepEqual(assemble(source), bytes);
});

test("ASSERT! checks final program size without contributing bytes or source spans", () => {
    const source = `ASSERT! PROGRAM.length <= 0x41;
MAIN {
  UNROLL! _ IN 0..32 {
    ASSERT! PROGRAM.pages == 1;
    VERIFY b1;
  }
}
ASSERT! PROGRAM.length == 65;`;
    const {bytes, sourceLineAt} = assembleWithMap(source);
    assert.deepEqual(bytes, assemble("MAIN { " + "VERIFY b1;".repeat(32) + " }"));
    assert.equal(sourceLineAt(0), 2);
    assert.equal(sourceLineAt(64), 5);
    assert.doesNotMatch(disassemble(bytes), /ASSERT!/);
    assert.throws(() => assemble(source.replace("0x41", "64")), /Line 1: ASSERT! PROGRAM.length <= 64 failed \(actual 65\)/);
});

test("ASSERT! counts touched pages across boundaries and ignores empty payloads", () => {
    const example = n => `MAIN {
  CONST r0 0x${"ab".repeat(n)};
  CODEBLOCK! @hot { VERIFY b1; }
  DATA! @empty 0x;
  ASSERT! @empty.pages == 0;
  ASSERT! @hot.pages <= 1;
  ASSERT! @hot.end >= 2048;
}`;
    // Directory (1) + CONST header (4) + payload (2041) + VERIFY (2).
    const aligned = example(2041);
    assert.deepEqual(assemble(aligned), assemble(aligned.replace(/ASSERT!.*;/g, "")));
    assert.throws(() => assemble(example(2042)), /Line 6: .*@hot.pages.*actual 2/);
});

test("ASSERT! requires a known span, a comparison and a nonnegative integer", () => {
    assert.throws(() => assemble("MAIN { ASSERT! @unknown.start == 0; }"), /Undefined label @unknown/);
    for (const expr of ["PROGRAM.start == 0", "PROGRAM.length = 1", "r1 == 1", "PROGRAM.length > -1",
        "PROGRAM.pages == 1+0", "PROGRAM.length == 9007199254740993", "@tag.end > @tag.start", "@tag.length == 1 {}"])
        assert.throws(() => assemble(`MAIN { ASSERT! ${expr}; }`), /ASSERT!|PROGRAM/);
    assert.throws(() => assemble("MAIN { BATCH { ASSERT! PROGRAM.length == 1; } }"), /BATCH/);
    assert.throws(() => assemble("MAIN { CODEBLOCK! @tag { ASSERT! PROGRAM.length == 1; } }"), /must contain/);
});

test("u64le and u64be spell exact bytes even above Number.MAX_SAFE_INTEGER", () => {
    assert.deepEqual(assemble("MAIN { CONST r0 u64le(0x0102030405060708); CONST r1 U64LE( 1000 ); }"),
        assemble("MAIN { CONST r0 0x0807060504030201; CONST r1 0xe803000000000000; }"));
    const source = "MAIN { CONST r0 u64be( 0 ) AS @zero; VERIFY_EQUAL r0 U64BE(18446744073709551615); " +
        "DATA! @fee u64be(0x3e8); SLICE BYTES r1 PROGRAM @fee; SLICE BYTES r2 PROGRAM @zero; }";
    const bytes = assemble(source);
    assert.deepEqual(bytes, assemble("MAIN { CONST r0 0x0000000000000000 AS @zero; VERIFY_EQUAL r0 0xffffffffffffffff; " +
        "DATA! @fee 0x00000000000003e8; SLICE BYTES r1 PROGRAM @fee; SLICE BYTES r2 PROGRAM @zero; }"));
    assert.deepEqual(assemble(disassemble(bytes)), bytes);
});

test("ASCII punctuation remains data and source spans refer to the original text", () => {
    const literal = 'ascii( "A,  #;{} \\" \\\\ AS @fake" )';
    const payload = "0x" + Buffer.from('A,  #;{} " \\ AS @fake').toString("hex");
    const statement = "CONST r0," + literal + " AS @tag;";
    const source = "MAIN {\n" + statement + " # comment\nSLICE BYTES r1 PROGRAM @tag; VERIFY_EQUAL r1 " + literal + "; }";
    const {bytes, sourceAt} = assembleWithMap(source);
    assert.deepEqual(bytes, assemble(source.replaceAll(literal, payload)));
    const first = sourceAt(1);
    assert.equal(source.slice(first.from, first.to), statement);
    assert.equal(sourceAt(bytes.length - 1).line, 3);
    const call = 'ROUTINE f0(r0,r1) RETURNS () { VERIFY r0; } MAIN { CALL f0 ARGS ascii(""),ascii("a,b") CLOBBER; }';
    assert.deepEqual(assemble(call), assemble(call.replace('ascii(""),ascii("a,b")', "0x 0x612c62")));
});

test("typed literals reject invalid text, word overflow and numeric operand positions", () => {
    for (const literal of ["u64le(18446744073709551616)", "u64le(-1)", "u64be(0x10000000000000000)",
        'ascii("🍎")', 'ascii("bad\\n")', 'ascii("bad\t")', 'ascii("unclosed)', 'ascii("a\nb")'])
        assert.throws(() => assemble("MAIN {\n CONST r0 " + literal + "; }"), /Line 2/);
    assert.throws(() => assemble('MAIN { READ r0 ascii("A"); }'), /byte string/);
    assert.throws(() => assemble("MAIN { READ r0 u64be(3); }"), /byte string/);
});

test("UNROLL! reloads an eight-byte word even when the body overwrites it", () => {
    const source = `MAIN {
  UNROLL! r0 IN 1..9 STEP 3 {
    ADD r0 r0 b1;
  }
}`;
    const {bytes, sourceAt} = assembleWithMap(source);
    const words = ["0100000000000000", "0400000000000000", "0700000000000000"];
    assert.equal(Buffer.from(bytes).toString("hex"), "00" + words.map(w => "2008" + w + "800011").join(""));
    for (const [i, base] of [1, 14, 27].entries()) {
        assert.equal(sourceAt(base).generated, `CONST r0 0x${words[i]};`);
        assert.equal(sourceAt(base).line, 2);
        assert.equal(sourceAt(base + 9).line, 2);
        const op = sourceAt(base + 10);
        assert.equal(source.slice(op.from, op.to), "ADD r0 r0 b1;");
    }
    assert.deepEqual(assemble("MAIN { UNROLL! r14 IN 0xfffffffffffffffe..18446744073709551616 {} }"),
        assemble("MAIN { CONST r14 0xfeffffffffffffff; CONST r14 0xffffffffffffffff; }"));
});

test("UNROLL! _ copies only the body and maps every copy to its source", () => {
    const source = `MAIN {
  CODEBLOCK! @span {
    UNROLL! _ IN 3..10 STEP 2 {
      HASH r0 32 r0;
      MOVE r1 r0;
    }
  }
  SLICE BYTES r2 PROGRAM @span;
}`;
    const body = "HASH r0 32 r0; MOVE r1 r0;";
    const {bytes, sourceLineAt} = assembleWithMap(source);
    assert.deepEqual(bytes, assemble(`MAIN { CODEBLOCK! @span { ${body.repeat(4)} } SLICE BYTES r2 PROGRAM @span; }`));
    const stride = assemble(`MAIN { ${body} }`).length - 1;
    for (let i = 0; i < 4; i++) {
        assert.equal(sourceLineAt(1 + i * stride), 4);
        assert.equal(sourceLineAt((i + 1) * stride), 5);
    }
    assert.equal(sourceLineAt(1 + 4 * stride), 8);
    assert.deepEqual(assemble("MAIN { REPEAT(0..=1) { UNROLL! _ IN 0..2 { MOVE r1 i; } } }"),
        assemble("MAIN { REPEAT(0..=1) { MOVE r1 i; MOVE r1 i; } }"));
});

test("UNROLL! _ requires progress and keeps other placeholders invalid", () => {
    for (const body of ["", "RAW! 0x;"])
        assert.throws(() => assemble(`MAIN { UNROLL! _ IN 0..18446744073709551616 { ${body} } }`), /emits bytes/);
    assert.throws(() => assemble("MAIN { UNROLL! _ IN 0..18446744073709551616 { VERIFY b1; } }"), /4,000,000/);
    assert.throws(() => assemble("MAIN { UNROLL! _ IN 0..3 STEP _ { VERIFY b1; } }"), /unfinished/);
    assert.throws(() => assemble("MAIN { VERIFY _; }"), /unfinished/);
    assert.throws(() => assemble("MAIN { UNROLL! 32 { VERIFY b1; } }"), /Use UNROLL!/);
});

test("UNROLL! preserves runtime ordinals, enclosing lengths and labels", () => {
    const expanded = assembleWithMap(`ROUTINE f0() RETURNS () {
  REPEAT(0..=2) {
    UNROLL! r1 IN 0..2 {
      UNROLL! r2 IN 0..2 {
        ADD r3 r2 i;
      }
    }
  }
}
MAIN {
  CODEBLOCK! @span { UNROLL! r0 IN 0..3 { SLICE BYTES r1 PROGRAM @after; } }
  SLICE BYTES r2 PROGRAM @span;
  CONST r4 0xab AS @after;
}`);
    const inner = "CONST r2 0x0000000000000000; ADD r3 r2 i; CONST r2 0x0100000000000000; ADD r3 r2 i;";
    const explicit = `ROUTINE f0() RETURNS () {
  REPEAT(0..=2) { CONST r1 0x0000000000000000; ${inner} CONST r1 0x0100000000000000; ${inner} }
}
MAIN {
  CODEBLOCK! @span {
    ${[0, 1, 2].map(i => `CONST r0 0x0${i}00000000000000; SLICE BYTES r1 PROGRAM @after;`).join("\n")}
  }
  SLICE BYTES r2 PROGRAM @span;
  CONST r4 0xab AS @after;
}`;
    assert.deepEqual(expanded.bytes, assemble(explicit));
    const mapped = Array.from(expanded.bytes, (_, offset) => expanded.sourceLineAt(offset));
    assert.equal(mapped.filter(line => line === 5).length, 4 * 3);
    assert.deepEqual(assemble(disassemble(expanded.bytes)), expanded.bytes);
});

test("UNROLL! enforces expanded limits and never creates a runtime ordinal", () => {
    for (const header of ["r15 IN 0..1", "r1 IN 0..=2", "r1 IN 2..2", "r1 IN 3..2", "r1 IN 0..4 STEP 0",
        "r1 IN 0..4 STEP -1", "r1 IN 0..18446744073709551617", "r1 IN 0..2 STEP 18446744073709551616"])
        assert.throws(() => assemble(`MAIN { UNROLL! ${header} {} }`), AssemblyError);
    assert.throws(() => assemble("MAIN { UNROLL! r0 IN 0..2 { MOVE r1 i; } }"), /ordinal/);
    assert.throws(() => assemble("MAIN { UNROLL! r0 IN 0..2 { DATA! @a 0xaa; } }"), /labels outside/);
    assert.throws(() => assemble("MAIN { UNROLL! r0 IN 0..18446744073709551616 {} }"), /4,000,000/);
    assert.throws(() => assemble("MAIN { REPEAT(0..=1) { UNROLL! r0 IN 0..26 {} } }"), /255/);
    assert.throws(() => assemble("MAIN { BATCH { UNROLL! r0 IN 0..2 {} } }"), /Only CALL/);
});

test("identical instructions fold to a count without introducing a word load", () => {
    const plain = "MAIN {\n" + "  HASH r0 32 r0;\n".repeat(32) + "}";
    const bytes = assemble(plain);
    const compact = disassemble(bytes);
    assert.equal(compact, "MAIN {\n  UNROLL! _ IN 0..32 {\n    HASH r0 32 r0;\n  }\n}");
    assert.deepEqual(assemble(compact), bytes);
    assert.equal(disassemble(bytes, 0xda, {foldUnrolls:false}), plain);
});

test("only standalone calls fold, preserving batches and program labels", () => {
    const call = "CALL f0 EXEC CLOBBER;";
    const bytes = assemble(`ROUTINE f0() RETURNS () { VERIFY b1; }
MAIN {
  BATCH { ${call.repeat(3)} }
  CODEBLOCK! @calls { ${call.repeat(3)} }
  SLICE BYTES r0 PROGRAM @calls;
}`);
    const compact = disassemble(bytes);
    assert.match(compact, /CODEBLOCK! @label_1 \{\s+UNROLL! _ IN 0\.\.3 \{\s+CALL f0/);
    assert.deepEqual(assemble(compact), bytes);
});

test("an indexed run keeps its first word even after identical loads", () => {
    const bytes = assemble(`MAIN {
        ${"CONST r0 0x0000000000000000;".repeat(3)}
        CONST r0 0x0100000000000000;
        CONST r0 0x0200000000000000;
    }`);
    const compact = disassemble(bytes);
    assert.match(compact, /UNROLL! r0 IN 0\.\.3/);
    assert.doesNotMatch(compact, /UNROLL! _/);
    assert.deepEqual(assemble(compact), bytes);
});

test("disassembly folds complete equal bodies and keeps every CODEPOSITION", () => {
    const source = `MAIN {
  UNROLL! r2 IN 1..8 STEP 3 {
    IF r2 {
      SIGHASH r0 DEFAULT|CODEPOSITION;
    }
    ADD r2 r2 b1;
  }
}`;
    const bytes = assemble(source);
    assert.equal(disassemble(bytes), source);
    const plain = disassemble(bytes, 0xda, {foldUnrolls:false});
    assert.doesNotMatch(plain, /UNROLL!/);
    const positions = assembleWithMap(plain);
    assert.deepEqual(positions.bytes, bytes);
    const sites = Array.from(bytes.keys()).filter(i => bytes[i] === 0xd0);
    assert.equal(new Set(sites.map(positions.sourceLineAt)).size, 3);
    const changed = assemble(plain.replace("ADD r2 r2 b1;", "ADD r2 r2 b2;"));
    assert.doesNotMatch(disassemble(changed), /UNROLL!/);
});

test("folding respects branch boundaries and the last unsigned word", () => {
    const arm = "UNROLL! r0 IN 0..2 { ADD r1 r1 r0; }";
    const split = assemble(`MAIN { IF b1 { ${arm} } ELSE { ${arm} } }`);
    assert.doesNotMatch(disassemble(split), /UNROLL!/);
    const high = assemble("MAIN { UNROLL! r0 IN 0xfffffffffffffffd..0x10000000000000000 { VERIFY r0; } }");
    const source = disassemble(high);
    assert.match(source, /UNROLL! r0 IN 18446744073709551613\.\.18446744073709551616/);
    assert.deepEqual(assemble(source), high);
});

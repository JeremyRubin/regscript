import assert from "node:assert/strict";
import test from "node:test";
import {parseAssembly} from "./syntax.mjs";

test("separators and braces determine structure across lines and comments", () => {
    const source = "EMPTY u128 m0[35]; MAIN{REPEAT ( 0 ..= 34 ){IF\nm0 [ i ] {READ r2\n64;} # arm\n ELSE {} }}";
    const {records} = parseAssembly(source, true);
    assert.deepEqual(records.map(({op, args}) => [op, ...args]), [
        ["EMPTY", "u128", "m0[35]"], ["MAIN"], ["REPEAT", "34"], ["IF", "m0[i]"],
        ["READ", "r2", "64"], ["ELSE"], ["}"], ["}"]
    ]);
    assert.equal(records[4].line, 2);
});

test("declarations are consecutive, scoped and ordered", () => {
    for (const source of ["EMPTY u8 m1[1]; MAIN{}", "EMPTY u8 m0[1]; EMPTY u8 m0[1]; MAIN{}",
        "ROUTINE f1() RETURNS () {} MAIN{}", "ROUTINE f0() RETURNS () {} EMPTY u8 m0[1]; MAIN{}", "MAIN{} READ r0 1;",
        "MAIN{ROUTINE f0() RETURNS () {}}", "MAIN{} MAIN{}", "RAW! 0x; MAIN{}"]) {
        assert.throws(() => parseAssembly(source, true), /Line 1/);
    }
});

test("only assembler directives take a bang and # still starts a comment", () => {
    const {records} = parseAssembly("MAIN { #UNROLL r1 IN 0..8 {\n unroll! r0 in 0..3 { ADD r1 r1 r0; } }", true);
    assert.deepEqual(records.map(r => r.op), ["MAIN", "UNROLL!", "ADD", "}"]);
    for (const name of ["CODEBLOCK", "DEADCODE", "DATA", "UNROLL", "RAW", "ASSERT"])
        assert.throws(() => parseAssembly(`MAIN { ${name}; }`, true), new RegExp(`Use ${name}!`));
    for (const name of ["MAIN", "REPEAT", "CONST"])
        assert.throws(() => parseAssembly(`${name}!;`, true), /Unknown assembler directive/);
});

test("unfinished statements, unmatched braces and implicit ranges fail", () => {
    for (const source of ["READ r0 1", "IF b0 {READ r0 1}", "IF b0 {", "}",
        "REPEAT 3 {}", "REPEAT(1..=3) {}", "REPEAT(0..3) {}", "REPEAT(0..=3);", "READ r0 1 {}", "ELSE {}"]) {
        assert.throws(() => parseAssembly(source, false), /Line 1/);
    }
});

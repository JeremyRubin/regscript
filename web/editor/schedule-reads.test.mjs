import assert from "node:assert/strict";
import test from "node:test";
import {assemble, assembleWithMap} from "./assembly.mjs";
import {execution, layouts} from "./schedule-reads.mjs";

const padding = "UNROLL! _ IN 0..65536 { VERIFY b1; }";
const pages = Array.from({length:65}, (_, i) => i);

test("the page scanner resumes at the next header after extension operands", () => {
    const {bytes, sourceAt} = assembleWithMap(`EMPTY u256 m0[128]; MAIN {
        TXGET r0 INPUT_LEAFHASH b0; LOADPATH m0 b0;
        PATH TAPBRANCH r0 r0 m0 b0;
        TRIM m0 b0 b0; TRIM m0 ALL;
        SHA256STREAM UPDATE r1 IV FRAMED pop(m0):1 r0;
        SHA256STREAM FINALIZE r1 32 r1 b0 b1 b2 b3 b4 b5;
        JOIN r2 FRAMED r1 r0;
        SLICE BYTES r2 PROGRAM 0 2;
    }`);
    const {events} = execution(bytes);
    assert.equal(events.length, 1);
    assert.equal(events[0].kind, "program");
    assert.equal(sourceAt(events[0].at - 1).op, "SLICE");
});

test("IF arms share the incoming frontier and SIZE reads no program pages", () => {
    const code = assemble(`MAIN {
        LOAD32 r0;
        IF r0 { SLICE BYTES r1 PROGRAM 131072 1; } ELSE { ${padding} }
        SIZE r2 PROGRAM;
    }`);
    assert.deepEqual(execution(code).expiry, pages);
    const routine = `ROUTINE f0() RETURNS () { ${padding} }`;
    const skipped = assemble(routine + " MAIN { IF b0 { CALL f0 EXEC CLOBBER; } SIZE r2 PROGRAM; }");
    assert.deepEqual(execution(skipped).expiry, pages);
});

test("an aliased routine inherits the loop ordinal and reports both read sites", () => {
    const {bytes, sourceAt} = assembleWithMap(`ROUTINE f0() RETURNS () { SLICE BYTES[i] r0 PROGRAM 0 255; }
        ROUTINE f1(r0) RETURNS () = f0;
        ROUTINE f2() RETURNS () { ${padding} }
        MAIN {
            REPEAT(0..=8) { CALL f1 ARGS 0x78 RESTORE; }
            SLICE BYTES r0 PROGRAM 6143 2;
        }`);
    const {expiry, reads} = execution(bytes);
    assert.deepEqual(expiry, [64, 64, 64, 64, ...pages.slice(4)]);
    assert.equal(reads[1].offset, 2048);
    assert.equal(sourceAt(reads[1].sliceAt).op, "SLICE");
    assert.equal(sourceAt(reads[1].callAt).op, "CALL");
    assert.equal(reads[2].offset, 6143);
    assert.equal(reads[3].offset, 6144);
});

test("splitting a pair removes the terminator read after the callee jumps ahead", () => {
    const call = "CALL f0 EXEC CLOBBER; CALL f1 EXEC CLOBBER;";
    const source = `ROUTINE f0() RETURNS () { VERIFY b1; }
        ROUTINE f1() RETURNS () { SLICE BYTES r0 PROGRAM 131072 1; }
        MAIN {
            CONST r0 0x01;
            UNROLL! _ IN 0..1015 { VERIFY b1; }
            BATCH { ${call} }
            ${padding}
        }`;
    const code = assemble(source), before = execution(code);
    assert.equal(before.expiry[0], 64);
    assert.equal(before.reads[0].offset, 2047);
    assert.deepEqual([...layouts(code, before, new Set([1]))], []);
    const [trial] = layouts(code, before, new Set([0]));
    assert.equal(trial.method, "split");
    assert.deepEqual(trial.program, assemble(source.replace(`BATCH { ${call} }`, call)));
    assert.equal(execution(trial.program).expiry[0], 0);
    assert.deepEqual(code, assemble(source));
});

test("an indexed PROGRAM slice can observe a batch on its second visit", () => {
    const code = assemble(`ROUTINE f0() RETURNS () { VERIFY b1; }
        MAIN {
            REPEAT(0..=1) { SLICE BYTES[i] r1 PROGRAM 10 1; }
            BATCH { CALL f0 EXEC CLOBBER; CALL f0 EXEC CLOBBER; }
            IF b0 { ${padding} }
        }`);
    assert.equal(code[11], 0x5d);
    assert.deepEqual([...layouts(code, execution(code))], []);
});

test("grouping moves return masks with their routines and retargets parsed calls", () => {
    const code = assemble(`BUDGET 1000CU; EMPTY u8 m0[2];
        ROUTINE f0() RETURNS (r1) { ${padding} }
        ROUTINE f1() RETURNS () { VERIFY b1; }
        MAIN { IF b0 { CALL f1 EXEC CLOBBER; } CALL f0 EXEC RESTORE; }`);
    const [trial] = layouts(code, execution(code));
    assert.equal(trial.method, "group");
    assert.deepEqual(trial.program, assemble(`BUDGET 1000CU; EMPTY u8 m0[2];
        ROUTINE f0() RETURNS () { VERIFY b1; }
        ROUTINE f1() RETURNS (r1) { ${padding} }
        MAIN { IF b0 { CALL f0 EXEC CLOBBER; } CALL f1 EXEC RESTORE; }`));
});

test("summary reuse bounds a deep call tree around four nested loops", () => {
    const loop = "REPEAT(0..=255) { ".repeat(4) + "SLICE BYTES r1 PROGRAM 0 1;" + " }".repeat(4);
    let source = `ROUTINE f0() RETURNS () { ${loop} }`;
    for (let i = 0; i < 100; i++)
        source += `ROUTINE f${i + 1}() RETURNS () { CALL f${i} EXEC CLOBBER; CALL f${i} EXEC CLOBBER; }`;
    const code = assemble(source + `MAIN { ${padding} CALL f100 EXEC CLOBBER; }`);
    const analysis = execution(code);
    assert.equal(analysis.fallback, false);
    assert.equal(analysis.expiry[0], 64);
});

test("an oversized scan can pin all called pages only without PROGRAM slices", () => {
    const source = body => `ROUTINE f0() RETURNS () { ${body} }
        MAIN { IF b0 { UNROLL! _ IN 0..100001 { CALL f0 EXEC CLOBBER; } } }`;
    const pinned = execution(assemble(source("VERIFY b1;")));
    assert.equal(pinned.fallback, true);
    assert.equal(pinned.expiry[0], pinned.expiry.length - 1);
    assert.throws(() => execution(assemble(source("SLICE BYTES r0 PROGRAM 0 1;"))), /100,000.*events/);
});

import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import test from "node:test";
import {assemble, AssemblyError, disassemble} from "./assembly.mjs";

const encode = source => Buffer.from(assemble(source)).toString("hex");
const decode = hex => disassemble(Buffer.from(hex, "hex"));

test("published signature programs round-trip through named assembly", async () => {
    const vectors = [
        ["fips205_scalar_199_spend", null, 199],
        ["layered_ring_spend", null, 589],
        ["compact_wots_spends", "5", 93],
        ["wct_compact_radix128_spend", null, 219],
        ["shrincs_spend", "stateful", 224],
        ["shrincs_spend", "stateless", 231]
    ];
    for (const [name, branch, size] of vectors) {
        const path = new URL(`../../demo/vectors/${name}.json`, import.meta.url);
        const json = JSON.parse(await readFile(path, "utf8"));
        const hex = (branch ? json[branch] : json).program_hex;
        const source = decode(hex);
        assert.doesNotMatch(source, /RAW/);
        assert.equal(hex.length / 2, size);
        assert.equal(encode(source), hex);
    }
});

test("structured conditional, signed arithmetic destinations and curve ID use the specified bytes", () => {
    const source = [
        "LOADCURVE secp256k1", "IF b1", "  MUL r1 stack r2 r3",
        "ELSE", "  TIMELOCK REL_BLOCKS r5", "END", "SIGSITE",
        "SIGHASH r7 SINGLE|ANYONECANPAY", "BIP340SCHNORR r4 r0 r3 r7", "VERIFY r4"
    ].join("\n");
    const bytes = "b0230000b014110503b1200f0203b01205b01bd783b424000307b01304";
    assert.equal(encode(source), bytes);
    assert.equal(decode(bytes), source);
});

test("comments, empty literals and CompactSize lengths", () => {
    const example = " # input\n const r1, 0x # empty\nVERIFY_EQUAL r1 0x";
    assert.equal(encode(example), "b10000c1ff00");
    const long = "0x" + "f0".repeat(253);
    const source = "IF b1\n  CONST stack " + long + "\nEND";
    assert.equal(encode(source), "b01411fd020100bf00fdfd00" + "f0".repeat(253));
    assert.equal(decode(encode(source)), source);
});

test("accidental success markers and malformed assembly get source line diagnostics", () => {
    for (const [source, line] of [
        ["READ r15 4", 1], ["VERIFY r0 r1", 1], ["VERIFY_EQUAL stack z0", 1],
        ["READ r0 5\nSHA256 r1 r0", 2], ["CONST r0 0xf", 1],
        ["LOADCURVE 2", 1], ["TIMELOCK RESERVED1 b0", 1], ["MOVE r0 i", 1],
        ["REPEAT 0\nEND", 1], ["IF r0\nRAW 0x00", 1],
        ["IF b1\nELSE\nELSE\nEND", 3], ["REPEAT 2\nEND", 2]
    ]) assert.throws(() => assemble(source), e => e instanceof AssemblyError && e.line === line, source);
    assert.throws(() => decode("b0"), /Truncated/);
    assert.throws(() => decode("b000fd0000"), /Nonminimal/);
    assert.throws(() => decode("b014110104f0"), /Truncated/);
    for (const bytes of ["f0ab", "b113", "b02300fd2c01", "b014110101f0b0", "b01ef0"]) {
        const source = decode(bytes);
        assert.match(source, /RAW/);
        assert.equal(encode(source), bytes);
    }
});

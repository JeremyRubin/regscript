import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import test from "node:test";
import {fileURLToPath} from "node:url";
import {assemble, disassemble} from "../web/editor/assembly.mjs";

const cli = fileURLToPath(new URL("./schedule.mjs", import.meta.url));
const run = (...args) => spawnSync(process.execPath, [cli, ...args], {encoding: "utf8"});

test("explicit repacking leaves assembly invertible and refuses to overwrite files", t => {
    const dir = mkdtempSync(join(tmpdir(), "schedule-"));
    t.after(() => rmSync(dir, {recursive: true, force: true}));
    const input = join(dir, "input.reg"), output = join(dir, "repacked.reg");
    const fill = n => `CONST r0 0x${"00".repeat(n)};\n`;
    // Only the terminator of this batch needs page 63 after the
    // second routine reads page 64 and revisits all earlier pages.
    const batch = "BATCH { CALL f0 EXEC CLOBBER; CALL f1 EXEC CLOBBER; }";
    const source = `ROUTINE f0() RETURNS () { CONST r0 0x; }
ROUTINE f1() RETURNS () {
    SLICE BYTES r0 PROGRAM 131072 1;
    ${fill(508).repeat(251)}${fill(495)}
}
MAIN {
    ${fill(508).repeat(3)}${fill(504)}
    ${batch}
    CONST r0 0x;
    ASSERT! PROGRAM.pages == 65;
}`;
    writeFileSync(input, source);
    const original = assemble(source);
    assert.deepEqual(assemble(disassemble(original)), original);
    const report = run("suggest", input, "--explain");
    assert.equal(report.status, 0, report.stderr);
    assert.match(report.stdout, /UNCERTAIN/);
    assert.match(report.stdout, /page 63 .*BATCH terminator line .*131071/);
    assert.match(report.stdout, /split .*YES/);
    const repack = target => run("repack", input, target, "--using", "split");
    const result = repack(output);
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, /drops comments and ASSERT! checks/);
    const expected = assemble(source.replace(batch, "CALL f0 EXEC CLOBBER; CALL f1 EXEC CLOBBER;"));
    assert.deepEqual(assemble(readFileSync(output, "utf8")), expected);
    assert.notDeepEqual(expected, original);
    assert.match(run("check", output).stdout, /^YES/);
    assert.notEqual(repack(input).status, 0);
    assert.equal(readFileSync(input, "utf8"), source);
    assert.deepEqual(assemble(source), original);
});

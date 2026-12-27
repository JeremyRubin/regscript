// Usage: node web/wasm/schedule.test.mjs build/pages/wasm
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {join} from "node:path";
import test from "node:test";
import {assemble} from "../editor/assembly.mjs";
import {createCodec} from "../editor/schedule-codec.mjs";
import {dependencies, pagePlan, review} from "../editor/schedule.mjs";
import {createRunner} from "./runtime.mjs";

const read = file => readFile(join(process.argv[2], file));
const runner = await createRunner({wasmBytes:await read("register.wasm")});
const codec = await createCodec(await read("schedule.wasm"));
const examples = JSON.parse(await read("examples.json"));

for (const id of ["p2-forward", "p2-uncertain", "p2-split", "p2-matches"]) {
    test(id + " agrees with the reference planner and executes in the playground", async () => {
        assert.ok(examples.some(entry => entry.id === id));
        const {assembly, streamHex, leafVersion, scheduling} = JSON.parse(await read(id + ".json"));
        const program = assemble(assembly, leafVersion);
        const stream = Buffer.from(streamHex, "hex");
        function spend(bytes) {
            const result = runner.run({program:bytes, stream, leafVersion});
            assert.ok(result.ok, result.reason);
            assert.equal(result.successMarker, false);
        }
        spend(program);
        const {info, alternative} = review(codec, program, scheduling);
        assert.equal(info.answer, scheduling.answer);
        assert.equal(info.size, 1 + scheduling.bodyHex.length / 2);
        assert.deepEqual(info.matches, scheduling.matches);
        assert.deepEqual(info.vm, scheduling.witnessed ?? scheduling.execution);
        if (id === "p2-forward") {
            assert.equal(info.conflict, null);
            assert.deepEqual(dependencies(info.vm, info.matches, 64).execution, [0]);
            return;
        }

        assert.equal(info.conflict, 64);
        if (id === "p2-uncertain") {
            assert.equal(alternative(), null);
            return;
        }

        // Without a successful replay, a possible read cannot prove failure.
        const {bodyHex} = scheduling;
        const staticOnly = review(codec, program, {bodyHex}).info;
        assert.equal(staticOnly.answer, "uncertain");
        assert.deepEqual(staticOnly.vm, scheduling.execution);
        const trial = alternative();
        assert.equal(trial.info.answer, "yes");
        const {tape} = pagePlan(trial.info.vm, trial.info.matches);
        assert.equal(tape[0] & 63, 63); // Page 64 takes slot 63.
        assert.deepEqual(program, assemble(assembly, leafVersion));

        if (id === "p2-split") {
            assert.equal(trial.method, "split");
            const after = assemble(trial.source, leafVersion);
            assert.deepEqual(trial.program, after);
            const {offset, line, from, to} = trial.change;
            assert.equal(offset, program.findIndex((byte, i) => byte !== after[i]));
            assert.equal(line, trial.source.slice(0, from).split("\n").length);
            assert.match(trial.source.slice(from, to), /^CALL f0 EXEC CLOBBER;\s+CALL f1 EXEC CLOBBER;$/);
            assert.notDeepEqual(after, program);
            const body = Buffer.from(scheduling.splitBodyHex, "hex");
            assert.ok(codec.plan(after, {body}).check(tape));
            spend(after);
        } else {
            assert.equal(trial.method, "min6");
            assert.deepEqual(dependencies(info.vm, info.matches, 64).matches, [63]);
            assert.deepEqual(dependencies(trial.info.vm, trial.info.matches, 64).matches, []);
            assert.deepEqual(dependencies(trial.info.vm, trial.info.matches, 64).both, [61, 62]);
            assert.ok(trial.item.length < info.size * 1.01);
            const body = Buffer.from(scheduling.min6BodyHex, "hex");
            assert.deepEqual(trial.item, Uint8Array.of(4, ...body));
            assert.deepEqual(codec.plan(program, {body}).item(tape), trial.item);

            // A candidate can decode correctly and still have the original conflict.
            const fallback = review(codec, program, {...scheduling, min6BodyHex:bodyHex}).alternative();
            assert.equal(fallback.method, "local");
            assert.equal(fallback.info.answer, "yes");
        }
    });
}

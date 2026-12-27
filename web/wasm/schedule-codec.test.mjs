// Usage: node web/wasm/schedule-codec.test.mjs PATH_TO_SCHEDULE_WASM
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFile} from "node:fs/promises";
import test from "node:test";
import {createCodec} from "../editor/schedule-codec.mjs";

const codec = await createCodec(await readFile(process.argv[2]));

test("resident blocks need no tape and an equal-size item stays raw", () => {
    const resident = codec.plan(new Uint8Array(131072));
    assert.ok(resident.check());
    assert.equal(resident.matches.length, 64);
    assert.ok(resident.matches.every((end, page) => end === page));
    assert.ok(!resident.check([0]));
    const equal = codec.plan(new Uint8Array(5));
    assert.equal(equal.size, 5);
    assert.equal(equal.item(), null);
    assert.equal(codec.plan(new Uint8Array(1)), null);
});

test("precomputed stock bodies must actually decode to the selected bytes", () => {
    const program = new Uint8Array(65 * 2048);
    // demo/compact_zstd.py encode(program) with Zstd 1.5.7, selector omitted.
    const body = Buffer.from("fe000802000044000008000100fc9f07420200020002000200020002000200020002000200020002000200020003400000", "hex");
    const plan = codec.plan(program, {body});
    assert.equal(plan.size, 1 + body.length);
    assert.deepEqual(plan.item([0]), Uint8Array.of(4, ...body));
    assert.equal(codec.plan(program, {body:body.subarray(0, -1)}), null);
    assert.equal(codec.plan(program, {body:plan.item([0])}), null);
    for (const offset of [0, program.length - 1]) {
        const other = program.slice();
        other[offset] = 1;
        assert.equal(codec.plan(other, {body}), null);
    }
});

test("retaping must preserve every match source until its last destination", () => {
    const program = Uint8Array.from({length:65 * 2048}, (_, i) => i % 251);
    const plan = codec.plan(program);
    assert.equal(plan.matches[63], 64);
    assert.ok(plan.check([0]));
    assert.equal(plan.item([63]), null);
    assert.equal(plan.item([64]), null); // nonzero tape padding
    assert.equal(plan.item([]), null);
    const local = codec.plan(program, {local:true});
    assert.ok(local.matches.every((end, page) => end === page));
    assert.ok(local.check([63]));
    // Match the Python independent-page encoder, including selector and tape.
    assert.equal(createHash("sha256").update(local.item([0])).digest("hex"),
        "8057091d3595b7a97821a093dfbf889d280055514171db6e983508e0bf19d65a");
    const item = plan.item([1]);
    assert.equal(item[6], 1);
    assert.deepEqual(codec.plan(program, {body:item.subarray(1)}).matches, plan.matches);
    assert.equal(plan.item([0])[6], 0);
    assert.equal(item[6], 1);
});

import assert from "node:assert/strict";
import {test} from "node:test";
import {bufferBefore, dependencies, pagePlan} from "./schedule.mjs";

const pages = n => Array.from({length:n}, (_, p) => p);

test("the initial fill uses empty slots even when earlier pages have expired", () => {
    const vm = pages(64);
    assert.deepEqual(bufferBefore(vm, vm, 0), {slots:Array(64).fill(null), target:0});
    assert.deepEqual(bufferBefore(vm, vm, 63), {slots:[...pages(63), null], target:63});
});

test("preview retains expired pages until the tape replaces the lowest available slot", () => {
    const vm = pages(66), matches = pages(66);
    vm[0] = matches[1] = vm[64] = 65;
    assert.deepEqual(bufferBefore(vm, matches, 64), {slots:pages(64), target:2});
    const slots = pages(64);
    slots[2] = 64;
    assert.deepEqual(bufferBefore(vm, matches, 65), {slots, target:3});
    assert.deepEqual(pagePlan(vm, matches).tape, Uint8Array.of(2 | (3 << 6), 0));
});

test("only the first conflict still has a buffer to display", () => {
    const vm = pages(66).fill(64, 0, 64);
    assert.deepEqual(bufferBefore(vm, vm, 64), {slots:pages(64), target:null});
    assert.equal(bufferBefore(vm, vm, 65), null);
});

test("inclusive lifetimes count both kinds of read once, plus the incoming page", () => {
    const vm = pages(66), matches = pages(66);
    vm.fill(64, 0, 63);
    matches[0] = matches[63] = 64;
    assert.deepEqual(dependencies(vm, matches, 64), {
        execution:pages(63).slice(1), matches:[63], both:[0]
    });
    assert.deepEqual(pagePlan(vm, matches), {peak:65, at:64, conflict:64, tape:null});
    matches[63] = 63;
    const plan = pagePlan(vm, matches);
    assert.equal(plan.peak, 64);
    assert.deepEqual(plan.tape, Uint8Array.of(63, 0));
});

test("the first 64 pages are implicit, then slot IDs pack across bytes", () => {
    assert.deepEqual(pagePlan(pages(64)).tape, new Uint8Array());
    const vm = pages(68);
    vm.fill(67, 0, 60);
    vm.fill(67, 64);
    // Slots 60, 61, 62, 63 in arrival order, six bits each, LSB first.
    assert.deepEqual(pagePlan(vm).tape, Uint8Array.of(0x7c, 0xef, 0xff));
});

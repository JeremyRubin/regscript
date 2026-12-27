// Offline authoring only. No edits or layout searches during ordinary assembly.
import {assembleWithMap, disassemble, PAGE_BYTES} from "./assembly.mjs";
import {execution, layouts} from "./schedule-reads.mjs";

export const SLOTS = 64;

// The first 64 pages have fixed slots. Later pages reuse the first slot
// whose previous page has passed both inclusive last uses.
function slotFor(page, slots, vm, matches) {
    return page < SLOTS ? page : slots.findIndex(old => vm[old] < page && matches[old] < page);
}

// Retain expired pages until overwritten. No placement exists beyond
// the first conflict, even if later arrivals would need fewer slots.
export function bufferBefore(vm, matches, arrival) {
    const slots = Array(SLOTS).fill(null);
    for (let page = 0; page < arrival; page++) {
        const slot = slotFor(page, slots, vm, matches);
        if (slot < 0) return null;
        slots[slot] = page;
    }
    const target = slotFor(arrival, slots, vm, matches);
    return {slots, target:target < 0 ? null : target};
}

// Count the incoming page once, even if none of its bytes will be read again.
export function pagePlan(vm, matches = vm) {
    const freed = new Uint16Array(vm.length + 1);
    const slots = Array(SLOTS).fill(null);
    const tape = new Uint8Array(Math.ceil(6 * Math.max(0, vm.length - SLOTS) / 8));
    let live = 0, peak = 0, at = 0, conflict = null;
    for (let page = 0; page < vm.length; page++) {
        live += 1 - freed[page];
        freed[Math.max(vm[page], matches[page]) + 1]++;
        if (live >= peak) { peak = live; at = page; }
        if (conflict !== null) continue;
        const slot = slotFor(page, slots, vm, matches);
        if (slot < 0) {
            conflict = page;
            continue;
        }
        slots[slot] = page;
        if (page < SLOTS) continue;
        const bit = (page - SLOTS) * 6;
        tape[bit >> 3] |= slot << (bit % 8);
        if (bit % 8 > 2) tape[(bit >> 3) + 1] |= slot >> (8 - bit % 8);
    }
    return {peak, at, conflict, tape:conflict === null ? tape : null};
}

export function dependencies(vm, matches, arrival) {
    const groups = {execution:[], matches:[], both:[]};
    for (let page = 0; page < arrival; page++) {
        const read = vm[page] >= arrival, copy = matches[page] >= arrival;
        if (read || copy) groups[read && copy ? "both" : read ? "execution" : "matches"].push(page);
    }
    return groups;
}

const unpack = hex => hex && Uint8Array.from(hex.match(/../g), pair => parseInt(pair, 16));

function analyze(codec, program, analysis, {bodyHex, witnessed, local} = {}) {
    const {expiry, reads, fallback} = analysis;
    const encoding = codec.plan(program, {body:unpack(bodyHex), local});
    if (bodyHex && !encoding) throw new Error("The published encoding does not reproduce these bytes.");
    const matches = encoding?.matches ?? expiry.map((_, page) => page);
    const upper = pagePlan(expiry, matches);
    // Only successful raw replays can establish a lower bound for execution.
    // Unreachable arms of a static IF can never certify a No.
    const lower = upper.tape ? null : pagePlan(witnessed ?? matches, matches);
    const proven = lower?.conflict != null;
    const plan = proven ? lower : upper;
    const vm = proven ? witnessed ?? matches.map((_, page) => page) : expiry;
    const answer = upper.tape ? "yes" : proven ? "no" : "uncertain";
    if (upper.tape && encoding && !encoding.check(upper.tape))
        throw new Error("Decoding with the new tape did not reproduce the program.");
    const info = {answer, vm, matches, reads, fallback, peak:plan.peak, at:plan.at, conflict:plan.conflict,
        decoded:program.length, size:encoding?.size ?? null, tapeBytes:Math.ceil((vm.length - SLOTS) * 6 / 8),
        encoder:encoding ? local ? "Page-local" : bodyHex ? "Stock" : "Browser" : "Execution only"};
    return {info, encoding, tape:upper.tape};
}

export function review(codec, program, sample = {}) {
    if (program.length <= SLOTS * PAGE_BYTES) throw new Error("Resident programs have no replacement tape.");
    const analysis = execution(program);
    const {info} = analyze(codec, program, analysis, sample);
    function alternative() {
        // Keep cross-page copies when the tuned stock encoding fits.
        if (info.matches.some((end, page) => end > page) && pagePlan(analysis.expiry).conflict === null) {
            const candidates = [["local", {local:true}]];
            if (sample.min6BodyHex) candidates.unshift(["min6", {bodyHex:sample.min6BodyHex}]);
            for (const [method, options] of candidates) {
                const next = analyze(codec, program, analysis, options);
                const item = next.tape && next.encoding?.item(next.tape);
                if (item && (info.answer !== "yes" || item.length < info.size || next.info.peak < info.peak))
                    return {method, info:next.info, item};
            }
        }
        const older = info.conflict === null ? [] : Object.values(dependencies(info.vm, info.matches, info.conflict)).flat();
        for (const {method, program:trial} of layouts(program, analysis, new Set(older))) {
            const bodyHex = method === "split" ? sample.splitBodyHex : undefined;
            const next = analyze(codec, trial, execution(trial), {bodyHex});
            if (!next.tape || !next.encoding || next.info.size >= trial.length) continue;
            if (info.answer === "yes" && info.size !== null && next.info.peak >= info.peak && next.info.size >= info.size) continue;
            const source = disassemble(trial);
            const {bytes, sourceAt} = assembleWithMap(source);
            if (bytes.length !== trial.length || !bytes.every((b, i) => b === trial[i]))
                throw new Error("The proposed assembly changed bytes on reassembly.");
            // Compare bytes because disassembly drops comments, labels and
            // source assertions even in sections that did not change.
            const offset = bytes.findIndex((b, i) => b !== program[i]);
            if (offset < 0) continue;
            const first = sourceAt(offset);
            // A two-call batch and its replacement each occupy four bytes.
            const last = method === "split" ? sourceAt(offset + 3) : first;
            const change = {offset, line:first.line, from:first.from, to:last.to};
            return {method, info:next.info, source, program:bytes, change};
        }
        return null;
    }
    return {info, alternative};
}

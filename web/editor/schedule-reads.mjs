// Browser counterpart of demo/program_schedule.py and program_alternatives.py.
// A possible read is sufficient to keep a page, never to prove a conflict.
import {PAGE_BYTES, scanProgramReads} from "./assembly.mjs";

const pageOf = offset => Math.floor(offset / PAGE_BYTES);

class AnalysisLimit extends Error {}

// Events mark the first byte *after* a linear read. A range entered at
// frontier h needs page p until max(h, last[p]), so summaries made at
// frontier zero are reusable across calls and loop iterations.
function summarize({events, signatures, mainStart}, size) {
    const indexed = events.some(e => e.indexed || e.selector === 0x30);
    const cache = new Map();
    let remaining = 500_000;
    function spend(n) {
        remaining -= n;
        if (remaining < 0) throw new AnalysisLimit("Summary work exceeded 500,000 visits and page merges.");
    }
    function after(pos) {
        let lo = 0, hi = events.length;
        while (lo < hi) {
            const mid = (lo + hi) >>> 1;
            if (events[mid].at <= pos) lo = mid + 1;
            else hi = mid;
        }
        return events[lo];
    }
    function walk(start, end, ordinal, depth) {
        if (depth > 291) throw new AnalysisLimit("Call and control depth exceeds 291.");
        spend(1);
        const key = `${start}:${end}:${indexed ? ordinal : ""}`;
        if (cache.has(key)) return cache.get(key);
        const last = new Map();
        function keep(page, until, read) {
            if (!last.has(page) || last.get(page).until < until)
                last.set(page, {until:Math.max(page, until), read});
        }
        function read(first, stop, frontier, sliceAt) {
            if (first >= stop) return frontier;
            const lo = pageOf(first), hi = pageOf(stop - 1);
            spend(hi - lo + 1);
            for (let page = lo; page <= hi; page++)
                keep(page, frontier, {offset:Math.max(first, page * PAGE_BYTES), sliceAt});
            return Math.max(frontier, hi);
        }
        function visit(first, stop, frontier, iteration = ordinal, callAt) {
            const child = walk(first, stop, iteration, depth + 1);
            spend(child.last.size);
            for (const [page, {until, read}] of child.last) {
                const origin = callAt !== undefined && read.callAt === undefined ? {...read, callAt} : read;
                keep(page, Math.max(frontier, until), origin);
            }
            return Math.max(frontier, child.peak);
        }
        let pos = start, frontier = 0;
        while (pos < end) {
            spend(1);
            const e = after(pos);
            if (!e || e.at > end) {
                frontier = read(pos, end, frontier);
                break;
            }
            frontier = read(pos, e.at, frontier);
            pos = e.at;
            if (e.kind === "call") {
                // The next batch ID or terminator is read after returning.
                const target = signatures[e.id];
                frontier = visit(target.start, target.end, frontier, ordinal, pos - 1);
            } else if (e.kind === "program") {
                const offset = e.start + (e.indexed ? (ordinal ?? 0) * e.length : 0);
                if (offset + e.length <= size) frontier = read(offset, offset + e.length, frontier, pos - 1);
            } else if (e.kind === "repeat") {
                // Without indexed reads the second visit starts at the final peak.
                const count = indexed ? e.count : Math.min(2, e.count);
                for (let j = 0; j < count; j++) frontier = visit(pos, e.end, frontier, j);
                pos = e.end;
            } else if (e.kind === "if") {
                let condition;
                if (e.selector >= 0x10 && e.selector < 0x30) condition = e.selector > 0x10 && e.selector < 0x20;
                else if (e.selector === 0x30 && ordinal !== undefined) condition = ordinal !== 0;
                // A read in one arm never advances the other arm's entry frontier.
                const yes = condition === false ? frontier : visit(pos, e.middle, frontier);
                const no = condition === true ? frontier : visit(e.middle, e.end, frontier);
                frontier = Math.max(yes, no);
                pos = e.end;
            } else throw new Error("Unknown execution read event.");
        }
        const result = {peak:frontier, last};
        cache.set(key, result);
        return result;
    }
    return walk(mainStart, size, undefined, 0).last;
}

export function execution(program) {
    const calls = new Set(), rewinds = new Set();
    let events = [], slices = false;
    const {signatures, mainStart} = scanProgramReads(program, e => {
        if (events?.length === 100_000) events = null;
        events?.push(e);
        if (e.kind === "call") calls.add(e.id);
        if (e.kind === "program") slices = true;
        if (e.kind === "repeat" && e.count > 1 && pageOf(e.at) < pageOf(e.end - 1)) rewinds.add(pageOf(e.at));
    });
    const expiry = Array.from({length:Math.ceil(program.length / PAGE_BYTES)}, (_, page) => page);
    const reads = [];
    const analysis = {events, signatures, mainStart, expiry, reads, fallback:false};
    try {
        if (!events) throw new AnalysisLimit("Scan exceeded 100,000 page-analysis events.");
        for (const [page, use] of summarize(analysis, program.length)) {
            expiry[page] = use.until;
            reads[page] = use.read;
        }
    } catch (error) {
        if (!(error instanceof AnalysisLimit) || slices) throw error;
        // Without PROGRAM slices, only calls and loops can rewind. A loop
        // body spans at most 255 bytes, crossing at most one page boundary.
        analysis.fallback = true;
        for (const page of rewinds) expiry[page] = page + 1;
        for (const id of calls) {
            const {start, end} = signatures[id];
            expiry.fill(expiry.length - 1, pageOf(start), pageOf(end - 1) + 1);
        }
    }
    return analysis;
}

// Split two zero-argument calls without moving the following bytes. Reject
// an edit if a PROGRAM read could observe any part of the changed range.
function split(program, events, older) {
    let left = program.length, right = 0;
    const trial = new Uint8Array(program);
    for (const {at, batchStart} of events) {
        if (batchStart === undefined || at !== batchStart + 3 || program[at] !== 0xff) continue;
        if (older.size && !older.has(pageOf(at))) continue;
        trial.set([0x5c, program[at - 2], 0x5c, program[at - 1]], batchStart);
        left = Math.min(left, batchStart);
        right = at + 1;
    }
    if (!right) return;
    for (const e of events)
        if (e.kind === "program" && e.start < right && left < e.start + e.length * (e.indexed ? 256 : 1)) return;
    return trial;
}

// Only independent bodies can move. Copy each descriptor with its body
// and retarget every parsed ID, including calls in unselected branches.
function group(program, {events, signatures, mainStart}) {
    if (signatures.some(s => !s.size)) return; // Aliased body.
    const last = signatures.map(() => -1);
    for (const e of events) {
        if (e.kind === "program" || (e.kind === "call" && e.at <= mainStart)) return;
        if (e.kind === "call") last[e.id] = e.at;
    }
    const order = signatures.map((_, i) => i).sort((a, b) => last[a] - last[b]);
    if (order.every((id, i) => id === i)) return;
    const trial = new Uint8Array(program), moved = [];
    let descriptor = signatures[0].descriptor, body = signatures[0].start;
    for (const [id, old] of order.entries()) {
        moved[old] = id;
        const s = signatures[old];
        const prefix = program.subarray(s.descriptor, signatures[old + 1]?.descriptor ?? signatures[0].start);
        trial.set(prefix, descriptor);
        trial.set(program.subarray(s.start, s.end), body);
        descriptor += prefix.length;
        body += s.size;
    }
    for (const e of events) if (e.kind === "call") trial[e.at - 1] = moved[e.id];
    return trial;
}

export function* layouts(program, analysis, older = new Set()) {
    const {events, signatures} = analysis;
    if (program.length <= 64 * PAGE_BYTES || !events || !signatures.length || signatures.some(s => s.arity)) return;
    // The caller must rescan, schedule and round-trip each trial before
    // offering it. Merely rearranging the bytes never certifies a fit.
    for (const method of ["split", "group"]) {
        const trial = method === "split" ? split(program, events, older) : group(program, analysis);
        if (trial) yield {method, program:trial};
    }
}

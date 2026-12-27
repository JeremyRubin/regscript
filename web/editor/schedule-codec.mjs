// Browser candidates for the scheduling tool. Like demo/basic_zstd.py,
// use raw literals, explicit distances and the predefined Zstd tables.
const LIMIT = 4_000_000, PAGE = 2048, SLOTS = 64, WINDOW = 16384;
const repeat = (n, value) => Array(n).fill(value);
const range = (n, start = 0) => Array.from({length:n}, (_, i) => start + i);

// Invert each predefined FSE transition. Given a symbol and the state
// after decoding it, recover the preceding state and its transition bits.
function inverse(counts) {
    const size = counts.reduce((sum, n) => sum + Math.abs(n), 0);
    const step = size / 2 + size / 8 + 3;
    const high = size - counts.filter(n => n < 0).length;
    const order = range(size).map(i => i * step % size).filter(i => i < high);
    for (let i = size - 1; i >= high; --i) order.push(i);
    const symbols = [];
    for (const [i, count] of counts.entries())
        for (let j = 0; j < Math.abs(count); ++j) symbols[order.shift()] = i;
    const table = counts.map(() => []);
    const next = counts.map(Math.abs);
    for (const [state, symbol] of symbols.entries()) {
        const value = next[symbol]++;
        const width = Math.clz32(value) - Math.clz32(size);
        const base = (value << width) - size;
        for (let bits = 0; bits < 1 << width; ++bits)
            table[symbol][base + bits] = {state, bits, width};
    }
    return table;
}

const LL = inverse([4, 3, ...repeat(11, 2), 1, 1, 1, ...repeat(9, 2), 3, 2, ...repeat(5, 1), ...repeat(4, -1)]);
const OF = inverse([...repeat(6, 1), 2, 2, 2, ...repeat(15, 1), ...repeat(5, -1)]);
const ML = inverse([1, 4, 3, ...repeat(6, 2), ...repeat(37, 1), ...repeat(7, -1)]);
const LL_BASE = [...range(16), 16, 18, 20, 22, 24, 28, 32, 40, 48, 64, 128, 256,
    512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072];
const ML_BASE = [...range(32, 3), 35, 37, 39, 41, 43, 47, 51, 59, 67, 83, 99, 131,
    259, 515, 1027, 2051, 4099, 8195, 16387, 32771, 65539, 131075];

function sequences(out, runs) {
    const count = runs.length;
    if (!count) { out.push(0); return; }
    if (count >= 128) out.push(128 + (count >> 8));
    out.push(count & 255, 0);
    let bits = 0, used = 0;
    function put(value, width) {
        bits |= value << used;
        used += width;
        while (used >= 8) {
            out.push(bits & 255);
            bits >>>= 8;
            used -= 8;
        }
    }
    function length(n, bases, code) {
        put(n - bases[code], Math.log2(bases[code + 1] - bases[code]));
    }
    // Zstd consumes the stream backwards. The final sequence needs
    // initial states but no following transition bits.
    let ll = 0, ml = 0, of = 0;
    for (let i = count - 1; i >= 0; --i) {
        const [literals, offset, match] = runs[i];
        const l = LL_BASE.findIndex(base => base > literals) - 1;
        const m = ML_BASE.findIndex(base => base > match) - 1;
        const o = 31 - Math.clz32(offset);
        const a = LL[l][ll], b = ML[m][ml], c = OF[o][of];
        if (i < count - 1) {
            put(c.bits, c.width);
            put(b.bits, b.width);
            put(a.bits, a.width);
        }
        ll = a.state; ml = b.state; of = c.state;
        length(literals, LL_BASE, l);
        length(match, ML_BASE, m);
        put(offset - (1 << o), o);
    }
    put(ml, 6);
    put(of, 5);
    put(ll, 6);
    out.push(bits | (1 << used));
}

function compress(bytes, start, end, history) {
    const block = bytes.subarray(start, end);
    const rle = block.every(byte => byte === block[0]);
    const runs = [], literals = [];
    if (!rle) {
        // A five-byte key is an exact integer. At most one previous
        // window is indexed, including matches that cross a block edge.
        const key = i => bytes[i] * 2 ** 32 + bytes[i+1] * 2 ** 24 + bytes[i+2] * 65536 + bytes[i+3] * 256 + bytes[i+4];
        const latest = new Map();
        for (let i = Math.max(0, start - history); i < start && i + 5 <= end; ++i)
            latest.set(key(i), i);
        let anchor = start, pos = start;
        while (pos + 5 <= end) {
            const value = key(pos), prev = latest.get(value);
            latest.set(value, pos);
            if (prev === undefined || (prev < start && pos - prev > history)) { ++pos; continue; }
            const distance = pos - prev;
            const count = pos - anchor;
            while (anchor < pos) literals.push(bytes[anchor++]);
            pos += 5;
            while (pos < end && bytes[pos] === bytes[pos - distance]) ++pos;
            runs.push([count, distance + 3, pos - anchor]); // skip repeat offsets
            anchor = pos;
        }
        while (anchor < end) literals.push(bytes[anchor++]);
    }
    const n = rle ? block.length : literals.length;
    const header = (n < 32 ? n << 3 : (n << 4) | (n < 4096 ? 4 : 12)) | Number(rle);
    const out = [header & 255];
    if (n >= 32) out.push(header >> 8 & 255);
    if (n >= 4096) out.push(header >> 16);
    if (rle) out.push(block[0]);
    else for (const byte of literals) out.push(byte);
    sequences(out, runs);
    return out;
}

function encode(program, local, prefix, tapeSize) {
    const n = program.length;
    const block = !tapeSize ? n : local ? PAGE : WINDOW;
    const out = new Uint8Array(prefix.length + tapeSize + n + (tapeSize ? 3 * Math.ceil(n / block) : 0));
    out.set(prefix);
    // Provisional FIFO retains every possible 16 KiB match source.
    for (let page = SLOTS; page * PAGE < n; ++page) {
        const bit = (page - SLOTS) * 6;
        const byte = prefix.length + (bit >> 3);
        const slot = (page % SLOTS) << (bit % 8);
        out[byte] |= slot;
        if (bit % 8 > 2) out[byte + 1] |= slot >> 8;
    }
    let pos = prefix.length + tapeSize;
    for (let start = 0; start < n; start += block) {
        const end = Math.min(n, start + block);
        let payload = compress(program, start, end, local ? 0 : WINDOW);
        if (tapeSize) {
            const raw = payload.length >= end - start;
            if (raw) payload = program.subarray(start, end);
            const header = (payload.length << 3) | (raw ? 0 : 4) | Number(end === n);
            out.set([header, header >> 8, header >> 16], pos);
            pos += 3;
        } else if (payload.length > n) return null;
        out.set(payload, pos);
        pos += payload.length;
    }
    return out.subarray(0, pos);
}

export async function createCodec(wasmBytes) {
    const {instance} = await WebAssembly.instantiate(wasmBytes);
    const vm = instance.exports;
    const memory = new Uint8Array(vm.memory.buffer);
    const input = vm.schedule_body();
    function plan(program, {body, local = false} = {}) {
        const n = program.length;
        if (!n || n > LIMIT) return null;
        const pages = Math.ceil(n / PAGE);
        const tapeSize = Math.ceil(Math.max(0, pages - SLOTS) * 6 / 8);
        const prefix = n < 253 ? [n] : n <= 65535 ? [253, n, n >> 8] : [254, n, n >> 8, n >> 16, n >> 24];
        const candidate = body ?? encode(program, local, prefix, tapeSize);
        if (!candidate || candidate.length >= LIMIT) return null;
        // The same WASM instance can service multiple before/after plans.
        // Always reload the original body before validating a new tape.
        function check(tape = []) {
            if (!tape || tape.length !== tapeSize) return false;
            memory.set(program, vm.schedule_program());
            memory.set(candidate, input);
            memory.set(tape, input + prefix.length);
            return Boolean(vm.schedule_check(candidate.length, n));
        }
        if (!check(candidate.subarray(prefix.length, prefix.length + tapeSize))) return null;
        let matches = range(pages);
        if (tapeSize) {
            const address = vm.schedule_plan(candidate.length, n);
            if (!address) return null;
            matches = Array.from(new Uint16Array(memory.buffer, address, pages));
        }
        const size = candidate.length + 1;
        function item(tape) {
            if (size >= n || !check(tape)) return null;
            const result = new Uint8Array(size);
            result[0] = 4;
            result.set(memory.subarray(input, input + candidate.length), 1);
            return result;
        }
        return {size, matches, check, item};
    }
    return {plan};
}

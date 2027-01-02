import {aluTable} from "./alu-table.mjs";
import {AssemblyError, memoryDeclarations, parseAssembly, sliceWidth} from "./syntax.mjs";
export {AssemblyError};

// Assembly notation for register leaves. The C VM owns execution.
const MAX_PROGRAM = 4_000_000;
export const PAGE_BYTES = 2048;
const WORD_LOAD = 10; // CONST header, one length byte and an eight-byte word.
const REGISTER_LEAF = 0xda;
const BANK_OPS = ["BREAD", "WRITE", "PUSH", "POP", "POPFRONT", "COUNT", "BWRITE", "PUSHFRONT"];
const BASE = new Map();
const POLICY = new Map();
const NAMES = new Map();

function define(family, number, name, destination, fields) {
    const spec = {family, number, name, destination, fields: fields ? fields.split(" ") : []};
    (family === 11 ? POLICY : BASE).set(number, spec);
    NAMES.set(name, spec);
}

for (const [number, name, fields] of [
    [0, "READ", "readLength"], [1, "SHA256STREAM", "streamMode streamState vector"],
    [3, "SLICE", "slice immediate immediate immediate"], [4, "JOIN_BITS", "src src immediate immediate"],
    [6, "JOIN", "vector"], [7, "PATH", "src src pathMode widths node"],
    [9, "DIGITS", "src immediate immediate immediate"],
    [12, "VERIFY_EQUAL", "rhs"], [13, "SIGHASH", "hashType"],
    [14, "CHAIN", "node chainStart immediate widths vector"]
]) define(number, number, name, name === "VERIFY_EQUAL" ? "register" : "destination", fields);

for (const [number, name, fields] of [
    [0, "CONST", "literal"], [1, "ARG", ""], [32, "MUL", "dest src src"],
    [42, "LOAD32", ""], [43, "LOADCOMPACT", ""]
]) define(11, number, name, "destination", fields);

for (const [number, name, fields] of [
    [17, "TIMELOCK ABS_HEIGHT", "src"], [18, "TIMELOCK REL_BLOCKS", "src"], [19, "VERIFY", "src"],
    [28, "TIMELOCK ABS_TIME", "src"],
    [29, "TIMELOCK REL_TIME512", "src"], [35, "LOADCURVE", "curve"]
]) define(11, number, name, null, fields);

define(11, 36, "BIP340SCHNORRVERIFY", "expectation", "src src src");
const unaryNames = ["PACK", "UNPACK", "PACKCOMPACT", "BYTEREV", "INVERT", "SIZE", "NOT"];
for (const [i, name] of unaryNames.entries()) {
    const mode = i < 2 ? 5 + 3 * i : 9 + i;
    NAMES.set(name, {family:13, number:mode, destination:"destination",
        fields:i < 2 ? ["src", "wordFormat"] : ["src"]});
}
NAMES.set("TXGET", {family:13, number:4, destination:"destination", fields:["txField"]});
define(11, 0x32, "PATH TAPBRANCH", "register", "src bank src");

const aluNames = ["ADD", "SUB", "NUMEQUAL", "LT", "AND", "OR", "XOR", "EQUAL", "BOOLAND", "BOOLOR"];
for (const [mode, name] of aluNames.entries())
    NAMES.set(name, {family:8, number:mode, destination:"destination", fields:["src", "src"]});
NAMES.set("MOVE", {family:6, destination:"destination", fields:["src"]});

// Only selector groups are ordered. The low three bits stay with their source.
const aluIndex = new Map();
aluTable.forEach((entry, index) => {
    if (entry !== 0xffff) aluIndex.set(entry, index);
});

function encodeAlu(mode, dst, left, right, out) {
    function selector(value) {
        if (value === 0x30) return 15;
        if ((mode < 4 || mode >= 8) && value >= 0x20 && value < 0x30) return 0x10;
        if (mode >= 8 && value > 0x10 && value < 0x20) return 0x11;
        return value;
    }
    let a = selector(left), b = selector(right);
    if (mode !== 1 && mode !== 3 && (a >> 3) > (b >> 3)) [a, b] = [b, a];
    const slot = aluIndex.get((mode << 8) | ((a >> 3) << 4) | (b >> 3));
    if (slot === undefined) invalid("Unsupported ALU operands.");
    out.push(0x80 + dst, (slot >> 5) * 8 + (a & 7), (slot & 31) * 8 + (b & 7));
}

const controls = new Map([
    ["VERIFY", 0x52], ["LOADCURVE", 0x55], ["TIMELOCK ABS_HEIGHT", 0x56],
    ["TIMELOCK REL_BLOCKS", 0x57], ["TIMELOCK ABS_TIME", 0x58], ["TIMELOCK REL_TIME512", 0x59]
]);
const packedControls = new Map([...controls].map(([name, header]) => [header, NAMES.get(name)]));

const stringIds = ["TapLeaf", "TapBranch", "TapSighash", "TapTweak", "BIP0340/challenge",
    "RegisterScript/BIP340SCHNORR/expand", "SLH128sPurePrefix"];
// IDs 7–15 remain unassigned SUCCESS markers.
stringIds[16] = "SHA256IV";
stringIds.push(...stringIds.slice(0, 6).map(name => name + "Midstate"));
export const stringNames = stringIds.filter(Boolean);
export const txFields = ["VERSION", "LOCKTIME", "INPUT_COUNT", "OUTPUT_COUNT", "INPUT_INDEX", "HAS_ANNEX",
    "INPUT_LEAFHASH", "INPUT_PREVOUT", "INPUT_SEQUENCE", "INPUT_AMOUNT", "INPUT_SCRIPT", "OUTPUT_AMOUNT", "OUTPUT_SCRIPT",
    "SPENDING_TOTAL", "TX_FEE"];
export const indexedField = id => id >= 6 && id <= 12;
export const reductionModes = ["L1", "L0", "L2SQ", "LINF", "DOT", "HAMMING"];
export const dequeInstructions = ["REDUCE", "MULADD", "ACC", "SPECSTR", "TRIM", "LOADPATH", ...BANK_OPS,
    ...memoryDeclarations, "BUDGET", "ROUTINE", "MAIN", "CALL", "BATCH"];
export const instructionNames = [...NAMES.keys(), "HASH", ...dequeInstructions, "REPEAT", "IF", "ELSE"];
const SIGHASH = new Map([[0, "DEFAULT"], [1, "ALL"], [2, "NONE"], [3, "SINGLE"],
    [129, "ALL|ANYONECANPAY"], [130, "NONE|ANYONECANPAY"], [131, "SINGLE|ANYONECANPAY"]]);
export const zeroSources = ['z""', "z256", "z2", "z3", "z4", "z5", "z6", "z7",
    "z8", "z12", "z16", "z24", "z32", "z48", "z64", "z128"];
const SLICE = ["bits", "bits[i]", "bytes", "bytes[i]"];

// The editor reads the same operand grammar used to encode instructions.
export function operandGrammar(name) {
    if (name === "REDUCE") return ["reduction", "destination", "src", "reductionSource", "immediate"];
    if (name === "MULADD") return ["destination", "dest", "src", "src", "src", "src"];
    if (name === "ACC") return ["register", "register", "src", "src"];
    if (name === "SPECSTR") return ["destination", "stringId"];
    if (name === "TRIM") return ["bank", "trimFront", "src"];
    if (name === "LOADPATH") return ["bank", "src"];
    if (name === "SHA256STREAM") return ["streamMode", "destination", "streamState", "vector"];
    if (name === "HASH") return ["destination", "digestWidth", "vector"];
    if (name === "BWRITE") return ["bank", "age", "register"];
    if (name === "BREAD") return ["register", "bank", "age"];
    if (name === "PUSH" || name === "PUSHFRONT" || name === "WRITE") return ["bank", "register"];
    if (BANK_OPS.includes(name)) return ["register", "bank"];
    if (name === "CALL") return ["routine", "arguments", "callMode"];
    if (name === "BATCH") return [];
    if (name === "EMPTY") return ["memoryType", "memorySlot"];
    if (name === "FILL") return ["initializer", "memoryType", "memorySlot"];
    if (name === "ROUTINE") return ["routineId"];
    if (name === "BUDGET") return ["computeUnits"];
    const spec = NAMES.get(name);
    if (!spec) return [];
    return spec.destination ? [spec.destination, ...spec.fields] : [...spec.fields];
}
export const sighashNames = [...SIGHASH.values()];
export const sliceModes = [...SLICE];
export const wordFormats = ["scriptnum", "ule", "ube"];

function invalid(message) { throw new Error(message); }

function integer(token, low = 0, high = 255) {
    if (!/^(?:\d+|0x[\da-f]+)$/i.test(token))
        invalid(`Expected an integer from ${low} to ${high}, received "${token}".`);
    const value = Number(token);
    if (!Number.isSafeInteger(value) || value < low || value > high)
        invalid(`Value ${token} is outside ${low} through ${high}.`);
    return value;
}

function literal(token, limit) {
    if (token.length > 2 + 2 * limit) invalid(`Literal exceeds ${limit} bytes.`);
    if (!/^0x(?:[\da-f]{2})*$/i.test(token)) invalid('Use 0x followed by pairs of hexadecimal digits.');
    const data = new Uint8Array((token.length - 2) / 2);
    for (let i = 0; i < data.length; i++) data[i] = parseInt(token.slice(2 + 2 * i, 4 + 2 * i), 16);
    return data;
}

function hex(data) {
    return "0x" + Array.from(data, byte => byte.toString(16).padStart(2, "0")).join("");
}

function register(token, allowPush) {
    const push = "push(m0)";
    if (allowPush && token.toLowerCase() === push) return 15;
    const match = /^r(\d+)$/i.exec(token);
    if (!match) invalid(`Expected r0 through r14${allowPush ? " or " + push : ""}, received "${token}".`);
    return integer(match[1], 0, 14);
}

function expectation(token) {
    if (token === "0" || token === "1") return 14 + Number(token);
    const id = register(token, false);
    if (id >= 14) invalid("Schnorr checks expect 0, 1 or a register r0 through r13.");
    return id;
}

function requireRegion(context, id) {
    if (id >= context.bankCount) invalid(`Undeclared memory region m${id}.`);
}

function source(token, looping, deque) {
    const bank = /^m(\d+)\[(\d+|i|oldest\+i)\]$/i.exec(token);
    if (bank) {
        const id = integer(bank[1], 0, 7);
        requireRegion(deque, id);
        const age = bank[2].toLowerCase();
        if ((age === "i" || age === "oldest+i") && !looping)
            invalid("An indexed memory source requires a loop ordinal.");
        return 0x40 + 8 * id + (age === "i" ? 6 : age === "oldest+i" ? 7 : integer(age, 0, 5));
    }
    if (token.toLowerCase() === "i") {
        if (!looping) invalid("The ordinal i requires an enclosing REPEAT.");
        return 48;
    }
    if (/^z/i.test(token)) {
        const index = zeroSources.indexOf(token.toLowerCase());
        if (index < 0) invalid("Unknown zero vector. Use b0 for one zero byte.");
        return 32 + index;
    }
    const constant = /^b(\d+)$/i.exec(token);
    if (constant) return 16 + integer(constant[1], 0, 15);
    return register(token, false);
}

function compact(n) {
    if (n < 253) return [n];
    if (n <= 65535) return [253, n & 255, n >>> 8];
    return [254, n & 255, (n >>> 8) & 255, (n >>> 16) & 255, n >>> 24];
}

function append(target, bytes) {
    if (bytes.length > MAX_PROGRAM - target.length) invalid("Program exceeds the 4,000,000-byte witness ceiling.");
    for (const b of bytes) target.push(b);
}

class Tokens {
    constructor(words) { this.words = words; this.pos = 0; }
    take(label) {
        if (this.pos === this.words.length) invalid(`Missing ${label}.`);
        return this.words[this.pos++];
    }
    get next() { return this.words[this.pos]; }
    get more() { return this.pos < this.words.length; }
    end() { if (this.more) invalid(`Unexpected operand "${this.words[this.pos]}".`); }
}

function vectorSelectors(tokens, looping, deque) {
    const segments = [];
    let expanded = 0;
    while (tokens.more) {
        const token = tokens.take("segment");
        const pop = /^pop\(m0\):(\d+)$/i.exec(token);
        const count = pop ? integer(pop[1], 1, 64) : 1;
        expanded += count;
        if (expanded > 64) invalid("A vector expands to at most 64 segments.");
        segments.push(pop ? 127 + count : source(token, looping, deque));
    }
    return segments;
}

function encodeStream(name, tokens, looping, out, deque) {
    const shorthand = name === "HASH";
    const mode = shorthand ? "FINALIZE" : tokens.take("mode").toUpperCase();
    if (mode !== "UPDATE" && mode !== "FINALIZE") invalid("Use SHA256STREAM UPDATE or FINALIZE.");
    const dst = register(tokens.take("destination"), true);
    const finish = mode === "FINALIZE";
    const width = finish ? integer(tokens.take("digestWidth"), 1, 32) - 1 : 0;
    const input = shorthand ? "IV" : tokens.take("state");
    const state = input.toUpperCase() === "IV" ? 0x20 : source(input, looping, deque);
    const framed = !shorthand && tokens.next?.toUpperCase() === "FRAMED";
    if (framed) tokens.take("FRAMED");
    const segments = vectorSelectors(tokens, looping, deque);
    const q = segments.length;
    out.push(0x10 + dst);
    if (finish && state === 0x20) {
        if (!framed && q && q < 8) out.push(q * 32 + width);
        else out.push(width, (framed ? 0x80 : 0) + q);
    } else {
        // Counts 1–7 in the second byte select an explicit state.
        out.push(width, (framed ? 0xc0 : 0) + Math.min(7, q + 1), state | (finish ? 128 : 0));
        if (q >= 6) out.push(q);
    }
    out.push(...segments);
}

function encodeField(type, tokens, looping, out, deque) {
    if (type === "vector") {
        const segments = vectorSelectors(tokens, looping, deque);
        out.push(segments.length, ...segments);
        return;
    }
    const token = tokens.take(type);
    switch (type) {
    case "dest": out.push(register(token, true)); break;
    case "bank": {
        const id = directoryId(token, "m", 63);
        requireRegion(deque, id);
        out.push(id);
        break;
    }
    case "txField": {
        const id = txFields.indexOf(token.toUpperCase());
        if (id < 0) invalid("Unknown TXGET field.");
        out.push(0x40 + id);
        if (indexedField(id)) out.push(source(tokens.take("index"), looping, deque));
        break;
    }
    case "chainStart": {
        const indexed = /^(r\d+)\[i\]$/i.exec(token);
        if (!indexed) out.push(source(token, looping, deque));
        else {
            if (!looping) invalid("An indexed chain start requires an enclosing REPEAT.");
            out.push(0x31 + register(indexed[1], false));
        }
        break;
    }
    case "src": out.push(source(token, looping, deque)); break;
    case "immediate": out.push(integer(token)); break;
    case "wordFormat": {
        const format = wordFormats.indexOf(token.toLowerCase());
        if (format < 0) invalid("Word format must be scriptnum, ule, or ube.");
        out.push(format);
        break;
    }
    case "readLength": out.push(integer(token, 1, 255)); break;
    case "digestWidth": out.push(integer(token, 1, 32)); break;
    case "node": out.push(token.toLowerCase() === "witness" ? 255 : source(token, looping, deque)); break;
    case "rhs":
        if (!token.toLowerCase().startsWith("0x")) {
            out.push(source(token, looping, deque));
            break;
        }
        {
            const data = literal(token, 255);
            if (data.length < 127) out.push(128 + data.length, ...data);
            else out.push(255, data.length, ...data);
        }
        break;
    case "literal": {
        // A skipped CONST can carry more bytes than an executed one can store.
        const data = literal(token, MAX_PROGRAM);
        out.push(...compact(data.length));
        append(out, data);
        break;
    }
    case "slice": {
        const flags = SLICE.indexOf(token.toLowerCase());
        if (flags < 0) invalid("SLICE mode must be bits, bytes, bits[i], or bytes[i].");
        if ((flags & 1) && !looping) invalid("An indexed SLICE requires an enclosing REPEAT.");
        const selector = source(tokens.take("source"), looping, deque);
        if (selector >= 64) invalid("SLICE has a six-bit source field; use BREAD into a register.");
        out.push(flags * 64 + selector);
        break;
    }
    case "pathMode": {
        const match = /^(leaf|node):(\d+)$/i.exec(token);
        if (!match) invalid("Use leaf:depth or node:depth for the PATH mode.");
        out.push((match[1].toLowerCase() === "leaf" ? 128 : 0) + integer(match[2], 0, 127));
        break;
    }
    case "widths": {
        const pair = /^(\d+):(\d+)$/.exec(token);
        if (!pair) invalid("Write widths as counterBytes:digestBytes, for example 4:16.");
        out.push((integer(pair[1], 1, 8) - 1) * 32 + integer(pair[2], 1, 32) - 1);
        break;
    }
    case "hashType": {
        const positioned = /\|CODEPOSITION$/i.test(token);
        const base = token.replace(/\|CODEPOSITION$/i, "");
        const name = base.toUpperCase();
        let value;
        if (/^r\d+$/i.test(base)) value = 0x10 + register(base, false);
        else {
            value = [...SIGHASH].find(([, label]) => label === name)?.[0] ??
                (/^(\d+|0x[\da-f]+)$/i.test(base) ? integer(base) : -1);
            if (!SIGHASH.has(value)) invalid("Expected a SIGHASH type or named register.");
        }
        if (value >= 0x10 && value < 0x1f) out.push(value + (positioned ? 16 : 0));
        else out.push((value & 3) | ((value & 128) >> 5) | (positioned ? 8 : 0));
        break;
    }
    case "curve": {
        const name = token.toLowerCase();
        if (["secp256k1", "p-521"].includes(name)) { out.push(0, name === "secp256k1" ? 0 : 1); break; }
        if (name !== "explicit") invalid("LOADCURVE requires secp256k1, P-521, or EXPLICIT p a b Gx Gy n.");
        const fields = ["p", "a", "b", "Gx", "Gy", "n"].map(label => literal(tokens.take(label), 66));
        const width = fields[0].length;
        if (!width || fields.some(field => field.length !== width))
            invalid("All six curve fields must have the same width from 1 to 66 bytes.");
        out.push(width);
        for (const field of fields) out.push(...field);
        break;
    }
    }
}

// Register f is unavailable as a source. Preserve 8f and cf for PROGRAM.
function shortSlice(unit, start, length, width) {
    if (unit === 0 && width === 8) {
        if (length === 1 && start < 64) return start;
        if (start === 0 && length >= 2 && length <= 56) return 64 + length;
    }
    if ((unit & 1) && !start && length >= 1 && length <= 48 && width === sliceWidth(SLICE[unit], length))
        return (unit === 1 ? 0x90 : 0xd0) + length - 1;
    return null;
}

function encodeSlice(dst, tokens, looping, out, deque) {
    const mode = tokens.take("unit").toLowerCase();
    const unit = SLICE.indexOf(mode);
    if (unit < 0 || ((unit & 1) && !looping)) invalid("Invalid SLICE unit or loop context.");
    const input = tokens.take("source");
    if (input.toUpperCase() === "PROGRAM") {
        const start = integer(tokens.take("start"), 0, 0x3fffff);
        const length = integer(tokens.take("length"), 1, 520);
        if (unit < 2 || integer(tokens.take("width"), 1, 520) !== length)
            invalid("PROGRAM slices require bytes without padding.");
        if (Math.max(start, length) <= 255) out.push(0x30 + dst, unit * 64 + 15, start, length);
        else {
            const field = start * 1024 + length;
            out.push(0xb0 + dst, 0x16 + (unit & 1), field >>> 24, field >>> 16 & 255, field >>> 8 & 255, field & 255);
        }
        return;
    }
    const src = source(input, looping, deque);
    if (src >= 64) invalid("Load a memory entry with BREAD before slicing it.");
    const start = integer(tokens.take("start"));
    const length = integer(tokens.take("length"));
    const size = sliceWidth(mode, length);
    const width = integer(tokens.take("width"), Math.max(1, size));
    const flags = unit * 64 + src;
    const tiny = src < 15 ? shortSlice(unit, start, length, width) : null;
    if (tiny !== null) out.push(0x30 + dst, tiny | 15, src * 16 + (tiny & 15));
    else if (src < 15 && (width === size || [2, 4, 8].includes(width))) {
        const pad = width === size ? 0 : Math.log2(width);
        out.push(0x30 + dst, flags + 16 * pad, start, length);
    } else out.push(0xb0 + dst, 0, flags, start, length, width);
}

function encodeInstruction(name, tokens, looping, out, deque) {
    if (name === "REDUCE") {
        const mode = reductionModes.indexOf(tokens.take("mode").toUpperCase());
        if (mode < 0) invalid("Unknown reduction mode.");
        const dst = register(tokens.take("destination"), true);
        const lhs = source(tokens.take("lhs"), looping, deque);
        const rhs = tokens.take("rhs");
        const scalar = !/^\d/.test(rhs);
        const width = integer(tokens.take("output width"), 1, 8);
        const right = scalar ? source(rhs, looping, deque) : integer(rhs);
        if (!scalar && mode === 0 && right < 32) out.push(0xa0 + dst, 128 + lhs, 8 * right + width - 1);
        else out.push(0xa0 + dst, lhs, right, (scalar ? 128 : 0) + mode * 8 + width - 1);
        return;
    }
    if (["MUL", "MULADD", "ACC"].includes(name)) {
        const lo = register(tokens.take("low destination"), name !== "ACC");
        const hi = register(tokens.take("high destination"), name !== "ACC");
        out.push(0xb0 + lo);
        if (name === "MUL") out.push(0xb0 + hi);
        else out.push(12, hi);
        encodeField("src", tokens, looping, out, deque);
        encodeField("src", tokens, looping, out, deque);
        if (name === "ACC") out.push(lo, hi);
        if (name === "MULADD") {
            encodeField("src", tokens, looping, out, deque);
            encodeField("src", tokens, looping, out, deque);
        }
        return;
    }
    if (name === "SPECSTR") {
        const dst = register(tokens.take("destination"), true);
        const token = tokens.take("string ID");
        const named = stringIds.indexOf(token);
        if (named < 0 && !/^(?:\d+|0x[\da-f]+)$/i.test(token)) invalid("Unknown SPECSTR name.");
        const id = named < 0 ? integer(token, 0, 23) : named;
        if (id >= 8 && id < 16) invalid("Unencodable SPECSTR ID.");
        out.push(0xd0 + dst, 0x30 + (id >= 16 ? id - 8 : id));
        return;
    }
    if (BANK_OPS.includes(name)) {
        return encodeDequeInstruction(name, tokens, looping, out, deque);
    }

    if (name === "TRIM" || name === "LOADPATH") {
        const id = directoryId(tokens.take("memory region"), "m", 63);
        requireRegion(deque, id);
        if (name === "LOADPATH") out.push(0xcf, id, source(tokens.take("input index"), looping, deque));
        else if (tokens.next?.toUpperCase() === "ALL") {
            tokens.take("ALL");
            out.push(0x5f, id | 0x80);
        } else {
            const front = source(tokens.take("front"), looping, deque);
            const back = source(tokens.take("back"), looping, deque);
            out.push(0x5f, id, front, back);
        }
        return;
    }

    if (name === "RAW!") { append(out, literal(tokens.take("hex bytes"), MAX_PROGRAM)); return; }
    if (name === "TIMELOCK" || (name === "PATH" && tokens.next?.toUpperCase() === "TAPBRANCH"))
        name += " " + tokens.take("mode").toUpperCase();
    if (name === "SHA256STREAM" || name === "HASH") return encodeStream(name, tokens, looping, out, deque);
    const spec = NAMES.get(name);
    if (!spec) invalid(`Unknown instruction "${name}".`);
    const dst = spec.destination === "expectation" ? expectation(tokens.take("expectation")) :
        spec.destination ? register(tokens.take(spec.destination), spec.destination === "destination") : 0;
    if (spec.family === 8) {
        const a = source(tokens.take("left source"), looping, deque);
        const b = source(tokens.take("right source"), looping, deque);
        return encodeAlu(spec.number, dst, a, b, out);
    }
    if (name === "MOVE") {
        out.push(0x60 + dst, 1, source(tokens.take("source"), looping, deque));
        return;
    }
    if (name === "DIGITS") {
        const src = source(tokens.take("source"), looping, deque);
        const offset = integer(tokens.take("offset"));
        const width = integer(tokens.take("width"), 1, 8);
        const count = integer(tokens.take("count"), 1, 64);
        const short = !offset && src < 15;
        const fields = (short ? src + 0x31 : src) * 512 + (count - 1) * 8 + width - 1;
        out.push(0x90 + dst, fields >>> 8, fields & 255);
        if (!short) out.push(offset);
        return;
    }
    if (name === "SLICE") return encodeSlice(dst, tokens, looping, out, deque);
    if (unaryNames.includes(name)) {
        const token = tokens.take("source");
        const src = name === "SIZE" && token.toUpperCase() === "PROGRAM" ? 15 : source(token, looping, deque);
        const format = spec.number < 11 ? wordFormats.indexOf(tokens.take("format").toLowerCase()) : 0;
        if (format < 0) invalid("Word format must be scriptnum, ule, or ube.");
        out.push(0xd0 + dst, (spec.number + format) * 16 + Math.min(src, 15));
        if (src >= 15) out.push(src);
        return;
    }
    if (name === "BIP340SCHNORRVERIFY") {
        const args = spec.fields.map(field => source(tokens.take(field), looping, deque));
        if (args.every(x => x < 15)) out.push(0x54, dst * 16 + args[0], args[1] * 16 + args[2]);
        else out.push(0xb0 + dst, 0x24, ...args);
        return;
    }
    if (name === "CHAIN" || name === "PATH") {
        const fields = [];
        for (const field of spec.fields) encodeField(field, tokens, looping, fields, deque);
        const [first, second, third, widths, last] = fields;
        out.push(spec.family * 16 + dst);
        if (name === "CHAIN" && (first < 15 || first === 255) && last <= 6)
            out.push(128 + last * 16 + (first & 15), second, third, widths, ...fields.slice(5));
        else if (name === "PATH" && second < 15 && (last < 15 || last === 255))
            out.push(first | 128, second * 16 + (last & 15), third, widths);
        else out.push(...fields);
        return;
    }
    if (controls.has(name)) out.push(controls.get(name));
    else if (name === "CONST") out.push(0x20 + dst);
    else {
        out.push(spec.family * 16 + dst);
        if (spec.family === 11) out.push(spec.number);
    }
    if (name === "JOIN_BITS") {
        const high = source(tokens.take("high"), looping, deque);
        const low = source(tokens.take("low"), looping, deque);
        const shift = integer(tokens.take("shift"), 0, 64);
        const width = integer(tokens.take("output width"), 1, 8) - 1;
        out.push(high | (width & 1) << 7, low | (width & 2) << 6, shift | (width & 4) << 5);
        return;
    }
    if (name === "JOIN" && tokens.next?.toUpperCase() === "FRAMED") {
        tokens.take("FRAMED");
        const segments = vectorSelectors(tokens, looping, deque);
        out.push(0x80 + segments.length, ...segments);
        return;
    }
    for (const field of spec.fields) encodeField(field, tokens, looping, out, deque);
}

function assembleBody(records, bodySizes, start = 0, end = records.length, deque = null, loops = 0, conditionals = 0) {
    const top = {name: "program", body: []};
    const frames = [top];
    for (let i = start; i < end; i++) {
        const {op: name, args} = records[i];
        const tokens = new Tokens(args);
        const frame = frames.at(-1);
        const out = frame.otherwise ?? frame.body;
        try {
            if (name === "UNROLL!") {
                frames.push({name, index:i, body:[]});
            } else if (name === "BATCH") {
                if (records[i + 1].op === "}") invalid("A BATCH needs at least one CALL.");
                out.push(0x5d);
                if (bodySizes) bodySizes[i] = 1;
                while (records[++i].op !== "}") {
                    const offset = out.length;
                    encodeCall(new Tokens(records[i].args), deque, out, true);
                    if (bodySizes) bodySizes[i] = out.length - offset;
                }
                out.push(0xff);
                if (bodySizes) bodySizes[i] = 1;
            } else if (name === "REPEAT" || name === "IF" || name === "DEADCODE!") {
                let argument;
                if (name === "REPEAT") {
                    argument = integer(tokens.take("last repeat ordinal"), 0, 255);
                    if (++loops > 4) invalid("Only four REPEAT blocks may nest.");
                } else {
                    argument = name === "DEADCODE!" ? 0x20 : source(tokens.take("condition"), loops || deque?.routine, deque);
                    if (++conditionals > 32) invalid("Only 32 IF blocks may nest.");
                }
                frames.push({name, argument, index: i, body: []});
            } else if (name === "ELSE") {
                frame.otherwise = [];
            } else if (name === "}") {
                frames.pop();
                const outer = frames.at(-1);
                const parent = outer.otherwise ?? outer.body;
                const headerStart = parent.length;
                if (frame.name === "UNROLL!") {
                    const header = records[frame.index];
                    const {reg, first, step, count} = header.unroll;
                    const load = reg !== "_";
                    const stride = (load ? WORD_LOAD : 0) + frame.body.length;
                    if (!stride) invalid(`UNROLL! _ on line ${header.line} needs a body that emits bytes.`);
                    if (count > (MAX_PROGRAM - parent.length) / stride)
                        invalid(`UNROLL! on line ${header.line} exceeds the 4,000,000-byte witness ceiling.`);
                    const dst = load ? register(reg, false) : null;
                    let word = first;
                    for (let copy = 0; copy < count; copy++) {
                        if (load) {
                            parent.push(0x20 + dst, 8);
                            for (let shift = 0n; shift < 64n; shift += 8n)
                                parent.push(Number((word >> shift) & 255n));
                            word += step;
                        }
                        append(parent, frame.body);
                    }
                    if (bodySizes) {
                        bodySizes[frame.index] = load ? WORD_LOAD : 0;
                        bodySizes[i] = (count - 1) * stride;
                    }
                    continue;
                }
                if (frame.name === "REPEAT") {
                    if (frame.body.length < 1 || frame.body.length > 255)
                        invalid(`REPEAT on line ${records[frame.index].line} has ${frame.body.length} body bytes; expected 1 through 255.`);
                    parent.push(0x50, frame.argument, frame.body.length);
                    loops--;
                } else {
                    // DEADCODE! embeds the assembled body as the payload of a skipped CONST r0.
                    const prefix = frame.name === "DEADCODE!" ? [0x20, ...compact(frame.body.length)] : [];
                    parent.push(0x53, frame.argument,
                        ...compact(prefix.length + frame.body.length), ...compact(frame.otherwise?.length ?? 0), ...prefix);
                    conditionals--;
                }
                if (bodySizes) bodySizes[frame.index] = parent.length - headerStart;
                append(parent, frame.body);
                if (frame.otherwise) append(parent, frame.otherwise);
            } else {
                const start = out.length;
                if (name === "CALL") encodeCall(tokens, deque, out, false);
                else encodeInstruction(name, tokens, loops || deque?.routine, out, deque);
                if (bodySizes) bodySizes[i] = out.length - start;
                if (out.length > MAX_PROGRAM) invalid("Program exceeds the 4,000,000-byte witness ceiling.");
            }
            tokens.end();
        } catch (error) {
            throw new AssemblyError(records[i].line, error.message);
        }
    }
    return Uint8Array.from(top.body);
}

export function assemble(sourceText, leafVersion = REGISTER_LEAF) {
    return assembleWithMap(sourceText, leafVersion).bytes;
}

export function assembleWithMap(sourceText, leafVersion = REGISTER_LEAF) {
    if (leafVersion !== REGISTER_LEAF) invalid("Expected Register Script leaf 0xda.");
    const {records, assertions} = parseAssembly(sourceText);
    const bodySizes = new Uint32Array(records.length);
    const ends = [], statements = [];
    function mapBytes(statement, size) {
        if (!size) return;
        ends.push((ends.at(-1) ?? 0) + size);
        statements.push(statement);
    }
    const bytes = assembleDeque(records, assertions, bodySizes, mapBytes);
    for (let i = 0; i < records.length; i++) mapBytes(records[i], bodySizes[i]);
    function sourceAt(offset) {
        if (!Number.isInteger(offset) || offset < 0 || offset >= bytes.length) return null;
        return mappedAt(offset, offset);
    }
    function mappedAt(offset, physical) {
        let low = 0, high = ends.length;
        while (low < high) {
            const middle = low + Math.floor((high - low) / 2);
            if (ends[middle] <= offset) low = middle + 1;
            else high = middle;
        }
        // Only the first copy needs a source map. The closing brace owns
        // the remaining copies, whose offsets map back into the first.
        const statement = statements[low];
        if (statement.unroll) {
            // Keep the source span but show the word at the actual PC.
            const end = physical + ends[low] - offset;
            const word = hex(bytes.subarray(end - 8, end));
            return {...statement, generated:`CONST ${statement.unroll.reg} ${word};`};
        }
        if (!statement.copies) return statement;
        const end = ends[low - 1];
        const stride = (ends[low] - end) / statement.copies;
        return mappedAt(end - stride + (offset - end) % stride, physical);
    }
    let embedded;
    // RAW! fragments can cross source statement boundaries. Check the final wire bytes.
    try {
        embedded = disassembleDeque(bytes, sourceAt);
    } catch (error) {
        if (!Number.isInteger(error.offset)) throw error;
        const statement = sourceAt(Math.min(error.offset, bytes.length - 1));
        throw new AssemblyError(statement?.line ?? 1, error.message);
    }
    return {bytes, embedded, sourceAt, sourceLineAt: offset => sourceAt(offset)?.line ?? null};
}

class Reader {
    constructor(bytes, start = 0, end = bytes.length, deque = null) {
        this.deque = deque;
        this.bytes = bytes;
        this.pos = start;
        this.end = end;
    }
    fail(detail) {
        const error = new Error(`Byte ${this.pos}: ${detail}`);
        error.offset = this.pos;
        throw error;
    }
    take(length) {
        if (length > this.end - this.pos) this.fail("Truncated instruction or body.");
        const data = this.bytes.subarray(this.pos, this.pos + length);
        this.pos += length;
        return data;
    }
    byte() { return this.take(1)[0]; }
    compact() {
        const first = this.byte();
        if (first < 253) return BigInt(first);
        const length = 2 ** (first - 252);
        const data = this.take(length);
        let value = 0n;
        for (let i = length - 1; i >= 0; i--) value = (value << 8n) + BigInt(data[i]);
        if (value < [253n, 65536n, 4294967296n][first - 253]) this.fail("Nonminimal CompactSize.");
        return value;
    }
    length() {
        const size = this.compact();
        if (size > BigInt(MAX_PROGRAM)) this.fail("Length exceeds the physical witness limit.");
        return Number(size);
    }
    child(length) {
        const start = this.pos;
        this.take(length);
        return new Reader(this.bytes, start, this.pos, this.deque);
    }
}

function showSource(value, reader, loops) {
    if (value < 15) return `r${value}`;
    if (value >= 16 && value <= 31) return `b${value - 16}`;
    if (value >= 32 && value <= 47) return zeroSources[value - 32];
    if (value === 48 && (loops || reader.deque?.routine)) return "i";
    if (value >= 0x40 && value < 0x80) {
        const mode = value & 7;
        if (mode >= 6 && !loops && !reader.deque.routine) reader.fail("Indexed memory source requires a loop ordinal.");
        return `m${(value - 0x40) >> 3}[${mode === 6 ? "i" : mode === 7 ? "oldest+i" : mode}]`;
    }
    reader.fail(`Invalid scalar selector ${hex([value])} in this context.`);
}

class Reserved extends Error {
    constructor(offset) { super(`Reserved SUCCESS encoding at byte ${offset}.`); this.offset = offset; }
}

function decodeStream(reader, loops, start, dst) {
    const field = reader.byte(), width = (field & 31) + 1;
    let count = field >>> 5, framed = false, finish = true, state = 0x20;
    if (!count) {
        const code = reader.byte();
        if (code > 0xc7) reader.fail("Invalid stream count code.");
        framed = code >= 0x80;
        if ((code > 0 && code < 8) || code > 0xc0) {
            const mode = reader.byte();
            finish = Boolean(mode & 128);
            state = mode & 127;
            if (finish && state === 0x20) reader.fail("Nonminimal explicit IV in FINALIZE.");
            if (!finish && width !== 1) reader.fail("Nonzero width field in UPDATE.");
            count = (code & 7) - 1;
            if (count === 6) {
                count = reader.byte();
                if (count < 6) reader.fail("Nonminimal stream selector count.");
            }
        } else count = code & 127;
    }
    const words = finish && state === 0x20 && !framed ? ["HASH", dst, width] :
        ["SHA256STREAM", finish ? "FINALIZE" : "UPDATE", dst, ...(finish ? [width] : []),
         state === 0x20 ? "IV" : showSource(state, reader, loops)];
    if (framed) words.push("FRAMED");
    if (count) words.push(decodeField("vector", reader, loops, start, count));
    return words.join(" ") + ";";
}

function decodeField(type, reader, loops, offset, value = type === "literal" ? reader.length() : reader.byte()) {
    switch (type) {
    case "chainStart":
        if (value < 0x31 || value > 0x3f) return showSource(value, reader, loops);
        if (!loops && !reader.deque.routine) reader.fail("Indexed chain start outside REPEAT.");
        return `r${value - 0x31}[i]`;
    case "src": return showSource(value, reader, loops);
    case "bank":
        if (value >= 64) reader.fail("Memory region ID exceeds 63.");
        return `m${value}`;
    case "txField":
        if (!txFields[value]) throw new Reserved(offset);
        return txFields[value] + (indexedField(value) ? " " + showSource(reader.byte(), reader, loops) : "");
    case "dest":
        if (value > 15) reader.fail("Invalid destination.");
        return value === 15 ? "push(m0)" : `r${value}`;
    case "immediate": return String(value);
    case "wordFormat":
        if (value >= wordFormats.length) reader.fail("Unknown word format.");
        return wordFormats[value];
    case "readLength":
        if (!value) reader.fail("READ requires a positive width.");
        return String(value);
    case "digestWidth":
        if (!value || value > 32) reader.fail("HASH width must be 1 through 32.");
        return String(value);
    case "vector": {
        if (value > 64) reader.fail("Vector has more than 64 selectors.");
        const parts = [];
        let expanded = 0;
        for (const selector of reader.take(value)) {
            if (selector >= 128 && selector <= 191) {
                expanded += selector - 127;
                parts.push("pop(m0):" + (selector - 127));
            } else {
                expanded++;
                parts.push(showSource(selector, reader, loops));
            }
        }
        if (expanded > 64) reader.fail("Vector expands beyond 64 segments.");
        return parts.join(" ");
    }
    case "slice":
        if ((value & 64) && !loops && !reader.deque?.routine) reader.fail("Indexed SLICE outside REPEAT.");
        return `${SLICE[value >>> 6]} ${showSource(value & 63, reader, loops)}`;
    case "widths": return `${1 + (value >>> 5)}:${1 + (value & 31)}`;
    case "pathMode": return `${value & 128 ? "leaf" : "node"}:${value & 127}`;
    case "node": return value === 255 ? "witness" : showSource(value, reader, loops);
    case "rhs": {
        if (value >= 128) {
            const size = value === 255 ? reader.byte() : value - 128;
            if (value === 255 && size < 127) reader.fail("Nonminimal equality literal.");
            return hex(reader.take(size));
        }
        return value === 255 ? hex(reader.take(reader.byte())) : showSource(value, reader, loops);
    }
    case "literal": {
        const data = reader.take(value);
        return reader.deque?.checking ? "" : hex(data);
    }
    case "hashType": {
        const positioned = value >= 32 || (value < 16 && (value & 8));
        const type = value < 16 ? SIGHASH.get((value & 3) | ((value & 4) << 5)) :
            (value & 15) < 15 ? "r" + (value & 15) : null;
        if (!type) reader.fail("Unassigned SIGHASH type.");
        return type + (positioned ? "|CODEPOSITION" : "");
    }
    case "curve": {
        if (value === 0) {
            const id = reader.compact();
            if (id > 1n) throw new Reserved(offset);
            return id === 0n ? "secp256k1" : "P-521";
        }
        if (value > 66) reader.fail("Explicit curve field exceeds 66 bytes.");
        const fields = Array.from({length: 6}, () => hex(reader.take(value)));
        return "EXPLICIT " + fields.join(" ");
    }
    }
}

function decodeSlice(reader, loops, operation, dst, line) {
    let mode, src, start, length, width;
    if (operation === 0x16 || operation === 0x17) {
        const field = reader.take(4).reduce((n, byte) => n * 256 + byte, 0);
        mode = operation === 0x16 ? "bytes" : "bytes[i]";
        src = "PROGRAM";
        start = field >>> 10;
        length = width = field & 1023;
        if (Math.max(start, length) <= 255) reader.fail("Nonminimal PROGRAM slice.");
        if (!length || length > 520) reader.fail("Invalid PROGRAM slice length.");
    } else {
        const flags = reader.byte();
        mode = SLICE[flags >>> 6];
        if (operation !== 0 && (flags & 15) === 15 && flags !== 0x8f && flags !== 0xcf) {
            const tail = reader.byte();
            const field = (flags & 240) | (tail & 15);
            if ((tail >> 4) === 15) reader.fail("Invalid short slice register.");
            src = "r" + (tail >> 4);
            if (field < 128) {
                mode = "bits";
                start = field < 64 ? field : 0;
                length = field < 64 ? 1 : field - 64;
                if (field >= 64 && (length < 2 || length > 56)) reader.fail("Invalid short slice length.");
                width = 8;
            } else {
                mode = field < 192 ? "bits[i]" : "bytes[i]";
                start = 0;
                length = (field & 63) - 15;
                width = sliceWidth(mode, length);
            }
        } else {
            start = reader.byte();
            length = reader.byte();
            const size = sliceWidth(mode, length);
            if (operation === 0) {
                src = showSource(flags & 63, reader, loops);
                width = reader.byte();
                if ((flags & 63) < 15 && [size, 2, 4, 8].includes(width)) reader.fail("Nonminimal register slice.");
            } else {
                src = flags === 0x8f || flags === 0xcf ? "PROGRAM" : showSource(flags & 15, reader, loops);
                const pad = flags >>> 4 & 3;
                width = pad ? 1 << pad : size;
                if (pad && width === size) reader.fail("Nonminimal slice width.");
                if (src !== "PROGRAM" && shortSlice(flags >>> 6, start, length, width) !== null)
                    reader.fail("Nonminimal register slice.");
            }
        }
        const size = sliceWidth(mode, length);
        if (!width || width < size) reader.fail("Invalid slice width.");
    }
    if (mode.endsWith("[i]") && !loops && !reader.deque.routine) reader.fail("Indexed SLICE outside REPEAT.");
    if (src === "PROGRAM") {
        reader.deque.slices?.push({line, start, length});
        reader.deque.event?.({kind:"program", at:reader.pos, start, length, indexed:mode === "bytes[i]"});
    }
    const pad = width === sliceWidth(mode, length) ? "" : " PAD " + width;
    return `SLICE ${mode.toUpperCase().replace("[I]", "[i]")} ${dst} ${src} ${start} ${length}${pad};`;
}

// Recognize only an entire CONST r0 arm. The ff marker has no payload.
function dataPayload(arm) {
    const {bytes, pos, end, deque} = arm;
    if (end - pos < 2 || bytes[pos] !== 0x20 || bytes[pos + 1] === 0xff) return null;
    const payload = new Reader(bytes, pos + 1, end, deque);
    const length = payload.length();
    return length === end - payload.pos ? payload : null;
}

// Decode only on request. Keep PROGRAM offsets numeric and use the original
// declarations and nesting depth when checking the proposed spelling.
function previewCode(bytes, {name, start, end}, context, loops, conditionals) {
    if (start === end) return null;
    const deque = {...context, checking:false, data:null};
    const lines = [];
    try {
        decodeBlock(new Reader(bytes, start, end, deque), lines, 1, loops, conditionals);
        const body = lines.join("\n");
        const {records} = parseAssembly(`MAIN {\n${body}\n}`);
        if (records.some(record => record.op === "RAW!")) return null;
        const rebuilt = assembleBody(records, null, 1, records.length, deque, loops, conditionals);
        if (rebuilt.length !== end - start || rebuilt.some((b, i) => b !== bytes[start + i])) return null;
        return `DEADCODE! ${name} {\n${body}\n}`;
    } catch (error) {
        if (!(error instanceof AssemblyError) && !Number.isInteger(error.offset)) throw error;
        return null;
    }
}

function decodeBlock(reader, lines, indent, loops, conditionals, parent = null) {
    const emit = text => { if (!reader.deque?.checking) lines.push("  ".repeat(indent) + text); };
    const scope = {start:reader.pos, end:reader.end, parent};
    let statement;
    for (;;) {
        // The next sibling starts after every child of the previous statement.
        if (statement) {
            statement.end = reader.pos;
            statement.after = lines.length;
        }
        if (reader.pos === reader.end) break;
        const start = reader.pos;
        statement = {start, line:lines.length, scope};
        reader.deque.statements?.push(statement);
        const header = reader.byte();
        const family = header >>> 4;
        const dst = header & 15;
        if (header === 0x50) {
            if (loops === 4) reader.fail("More than four enclosing loops.");
            const lastOrdinal = reader.byte();
            const length = reader.byte();
            if (!length) reader.fail("Invalid REPEAT body size.");
            reader.deque?.event?.({kind:"repeat", at:reader.pos, end:reader.pos + length, count:lastOrdinal + 1});
            emit(`REPEAT(0..=${lastOrdinal}) {`);
            decodeBlock(reader.child(length), lines, indent + 1, loops + 1, conditionals, statement);
            emit("}");
            continue;
        }
        const operation = family === 11 ? reader.byte() : family;
        if (header === 0x5f || header === 0xcf) {
            const region = reader.byte();
            const all = header === 0x5f && (region & 128);
            const bank = decodeField("bank", reader, loops, start, all ? region & 127 : region);
            if (header === 0xcf) emit(`LOADPATH ${bank} ${showSource(reader.byte(), reader, loops)};`);
            else if (all) emit(`TRIM ${bank} ALL;`);
            else {
                const front = showSource(reader.byte(), reader, loops);
                const back = showSource(reader.byte(), reader, loops);
                emit(`TRIM ${bank} ${front} ${back};`);
            }
            continue;
        }
        if (header === 0x5d) {
            emit("BATCH {");
            let id = reader.byte();
            if (id === 255) reader.fail("A BATCH needs at least one CALL.");
            do {
                emit("  " + decodeCall(reader, id, false, reader.pos - 1, start));
                id = reader.byte();
            } while (id !== 255);
            emit("}");
            continue;
        }
        if (header === 0x5c || header === 0x5e) {
            if (header === 0x5e && reader.deque.routine) reader.fail("RESTORE is only allowed in MAIN.");
            emit(decodeCall(reader, reader.byte(), header === 0x5e, start));
            continue;
        }
        if (family === 11 && operation >= 0x40 && operation <= 0xa6) {
            emit(decodeDequeInstruction(reader, operation, dst, loops || reader.deque.routine) + ";");
            continue;
        }
        if (header === 0x53) {
            if (conditionals === 32) reader.fail("More than 32 enclosing conditionals.");
            const selector = reader.byte();
            const condition = showSource(selector, reader, loops);
            const yesLength = reader.length();
            const noLength = reader.length();
            const yes = reader.child(yesLength);
            const no = reader.child(noLength);
            reader.deque?.event?.({kind:"if", at:yes.pos, middle:no.pos, end:no.end, selector});
            const payload = reader.deque?.data && condition === 'z""' && !noLength && dataPayload(yes);
            if (payload) {
                const {deque, bytes, pos, end} = payload;
                const source = deque.sourceAt?.(start);
                const literal = deque.sourceAt?.(yes.pos);
                const label = literal?.op === "CONST" && literal.args[2]?.toUpperCase() === "AS" ? literal.args[3] : null;
                const name = source?.name ?? label ?? `@data_${deque.data.length + 1}`;
                const data = {name, start:pos, end};
                deque.data.push(data);
                if (deque.checking) {
                    data.asCode = () => previewCode(bytes, data, deque, loops, conditionals + 1);
                    // Only explicitly assembled instructions get this extra tooling check.
                    if (source?.op === "DEADCODE!")
                        decodeBlock(payload, lines, indent + 1, loops, conditionals + 1);
                } else {
                    statement.payload = data;
                    emit(`DATA! ${name} ${hex(bytes.subarray(pos, end))};`);
                }
                continue;
            }
            emit(`IF ${condition} {`);
            decodeBlock(yes, lines, indent + 1, loops, conditionals + 1, statement);
            if (noLength) {
                emit("} ELSE {");
                decodeBlock(no, lines, indent + 1, loops, conditionals + 1, statement);
            }
            emit("}");
            continue;
        }
        if (family === 8) {
            const [x, y] = reader.take(2);
            const entry = aluTable[(x >> 3) * 32 + (y >> 3)];
            if (entry === 0xffff) throw new Reserved(start);
            const mode = entry >> 8;
            const operand = value => {
                if (mode >= 8 && value >= 0x12 && value <= 0x17) reader.fail("Invalid boolean literal.");
                return showSource(value === 15 ? 0x30 : value, reader, loops);
            };
            const a = operand(((entry >> 4) & 15) * 8 + (x & 7));
            const b = operand((entry & 15) * 8 + (y & 7));
            const dest = dst === 15 ? "push(m0)" : `r${dst}`;
            emit(`${aluNames[mode]} ${dest} ${a} ${b};`);
            continue;
        }
        const dest = dst === 15 ? "push(m0)" : "r" + dst;
        if (family === 9) {
            const fields = reader.byte() * 256 + reader.byte();
            const selector = fields >>> 9;
            const short = selector >= 0x31 && selector < 0x40;
            const src = showSource(short ? selector - 0x31 : selector, reader, loops);
            const offset = short ? 0 : reader.byte();
            if (selector < 15 && !offset) reader.fail("Nonminimal DIGITS offset.");
            emit(`DIGITS ${dest} ${src} ${offset} ${1 + (fields & 7)} ${1 + (fields >>> 3 & 63)};`);
            continue;
        }
        if (family === 10) {
            const [left, right] = reader.take(2);
            const flags = left & 128 ? right & 7 : reader.byte();
            const mode = reductionModes[flags >>> 3 & 15];
            if (!mode) throw new Reserved(start);
            if (left < 128 && flags < 8 && right < 32) reader.fail("Nonminimal REDUCE literal.");
            const lhs = showSource(left & 127, reader, loops);
            const rhs = left & 128 ? right >> 3 : flags & 128 ? showSource(right, reader, loops) : right;
            emit(`REDUCE ${mode} ${dest} ${lhs} ${rhs} ${1 + (flags & 7)};`);
            continue;
        }
        if (family === 13) {
            const value = reader.byte(), mode = value >> 4, arg = value & 15;
            if (mode < 3) emit(`SIGHASH ${dest} ${decodeField("hashType", reader, loops, start, value)};`);
            else if (mode === 3) {
                const id = arg < 8 ? arg : arg + 8;
                if (!stringIds[id]) throw new Reserved(start);
                emit(`SPECSTR ${dest} ${stringIds[id]};`);
            } else if (mode === 4) emit(`TXGET ${dest} ${decodeField("txField", reader, loops, start, arg)};`);
            else {
                const name = unaryNames[mode < 8 ? 0 : mode < 11 ? 1 : mode - 9];
                const selector = arg === 15 ? reader.byte() : arg;
                if (arg === 15 && selector < 15) reader.fail("Nonminimal unary source.");
                const src = name === "SIZE" && selector === 15 ? "PROGRAM" : showSource(selector, reader, loops);
                const format = mode < 11 ? " " + wordFormats[(mode - 5) % 3] : "";
                emit(`${name} ${dest} ${src}${format};`);
            }
            continue;
        }
        if (header === 0x54) {
            const [a, b] = reader.take(2);
            const e = a >> 4;
            if ((a & 15) === 15 || (b >> 4) === 15 || (b & 15) === 15) reader.fail("Invalid Schnorr register.");
            emit(`BIP340SCHNORRVERIFY ${e >= 14 ? e - 14 : "r" + e} r${a & 15} r${b >> 4} r${b & 15};`);
            continue;
        }
        if (family === 4) {
            const [a, b, shift] = reader.take(3);
            const width = 1 + (a >> 7) + ((b >> 7) << 1) + ((shift >> 7) << 2);
            if ((shift & 127) > 64) reader.fail("Invalid JOIN_BITS shift.");
            emit(`JOIN_BITS ${dest} ${showSource(a & 127, reader, loops)} ${showSource(b & 127, reader, loops)} ${shift & 127} ${width};`);
            continue;
        }
        if (family === 11 && (operation === 12 || (operation & 0xf0) === 0xb0)) {
            const name = operation === 12 ? "MULADD" : "MUL";
            const hi = operation === 12 ? reader.byte() : operation & 15;
            const words = [name, decodeField("dest", reader, loops, start, dst),
                decodeField("dest", reader, loops, start, hi)];
            for (const src of reader.take(operation === 12 ? 4 : 2)) words.push(showSource(src, reader, loops));
            emit(words.join(" ") + ";");
            continue;
        }
        if (family === 11 && operation === 32) throw new Reserved(start);
        if ((family === 3 || (family === 11 && [0, 0x16, 0x17].includes(operation)))) {
            emit(decodeSlice(reader, loops, operation, dst === 15 ? "push(m0)" : `r${dst}`, lines.length));
            continue;
        }
        if (family === 2 && reader.bytes[reader.pos] === 255) throw new Reserved(start);
        const packed = packedControls.get(header);
        const spec = packed || (family === 2 ? NAMES.get("CONST") :
            (family === 11 ? POLICY : BASE).get(operation));
        if (family === 11 && controls.has(spec?.name)) throw new Reserved(start);
        if (spec?.name === "PATH TAPBRANCH" && dst === 15) reader.fail("PATH TAPBRANCH requires a named register.");
        if (!spec || (!packed && !spec.destination && dst) || (spec.destination === "register" && dst === 15))
            throw new Reserved(start);
        const words = [spec.name];
        if (spec.destination === "expectation") words.push(dst >= 14 ? String(dst - 14) : `r${dst}`);
        else if (spec.destination) words.push(dst === 15 ? "push(m0)" : `r${dst}`);
        if (family === 2) {
            const length = reader.length();
            if (length) statement.payload = {line:lines.length, start:reader.pos, end:reader.pos + length};
            words.push(decodeField("literal", reader, loops, start, length));
        } else if (spec.name === "SHA256STREAM") {
            emit(decodeStream(reader, loops, start, words[1]));
            continue;
        } else if (spec.name === "JOIN") {
            const count = reader.byte();
            if (count === 1 && reader.bytes[reader.pos] < 128) words[0] = "MOVE";
            if (count & 128) words.push("FRAMED");
            if (count & 127) words.push(decodeField("vector", reader, loops, start, count & 127));
        } else if (family === 14) {
            const state = reader.byte();
            const short = state >= 128 && state < 240;
            const src = short ? (state & 15) === 15 ? 255 : state & 15 : state;
            words.push(decodeField("node", reader, loops, start, src));
            for (const field of ["chainStart", "immediate", "widths"]) words.push(decodeField(field, reader, loops, start));
            const count = short ? (state >> 4) & 7 : reader.byte();
            if (!short && count <= 6 && (state < 15 || state === 255)) reader.fail("Nonminimal CHAIN.");
            if (count) words.push(decodeField("vector", reader, loops, start, count));
        } else if (family === 7) {
            const prefix = reader.byte(), index = reader.byte();
            const short = prefix >= 128;
            words.push(showSource(prefix & 127, reader, loops), showSource(short ? index >> 4 : index, reader, loops));
            for (const field of ["pathMode", "widths"]) words.push(decodeField(field, reader, loops, start));
            const node = short ? (index & 15) === 15 ? 255 : index & 15 : reader.byte();
            if (!short && index < 15 && (node < 15 || node === 255)) reader.fail("Nonminimal PATH.");
            words.push(decodeField("node", reader, loops, start, node));
        } else if (spec.name === "BIP340SCHNORRVERIFY") {
            const args = reader.take(3);
            if (args.every(x => x < 15)) reader.fail("Nonminimal Schnorr check.");
            for (const arg of args) words.push(showSource(arg, reader, loops));
        } else for (const field of spec.fields) {
            const text = decodeField(field, reader, loops, start);
            if (text) words.push(text);
        }
        if (spec.name === "SLICE") {
            const [, dst, field, start, length, width] = words;
            const [mode, src] = field.split(" ");
            const pad = Number(width) === sliceWidth(mode, length) ? "" : " PAD " + width;
            emit(`SLICE ${mode.toUpperCase().replace("[I]", "[i]")} ${dst} ${src} ${start} ${length}${pad};`);
        } else emit(words.join(" ") + ";");
    }
}

// The next word load into the same register at this depth is the only
// candidate boundary. A dedent ends the search, including at ELSE.
function indexedRun(lines, at) {
    const load = /^( +)CONST (r\d+) (0x[\da-f]{16});$/;
    const start = load.exec(lines[at]);
    if (!start) return null;
    const [, indent, reg, literal] = start;
    let next = at + 1;
    for (; next < lines.length && lines[next].startsWith(indent); ++next) {
        const candidate = load.exec(lines[next]);
        if (candidate && candidate[1] === indent && candidate[2] === reg) break;
    }
    const span = next - at;
    if (at + 3 * span > lines.length || !lines[next].startsWith(indent)) return null;
    const word = hex => BigInt("0x" + hex.slice(2).match(/../g).reverse().join(""));
    const first = word(literal), step = word(load.exec(lines[next])[3]) - first;
    if (step <= 0n) return null;

    let last = first;
    while (next + span <= lines.length) {
        const head = load.exec(lines[next]);
        if (!head || head[1] !== indent || head[2] !== reg || word(head[3]) !== last + step) break;
        let i = 1;
        while (i < span && lines[at + i] === lines[next + i]) i++;
        if (i !== span) break;
        last += step;
        next += span;
    }
    if (next < at + 3 * span) return null;
    // The original exclusive end is ambiguous. Use the smallest one.
    const stride = step === 1n ? "" : ` STEP ${step}`;
    return {next, body:at + 1, end:at + span, indent, header:`${indent}UNROLL! ${reg} IN ${first}..${last + 1n}${stride} {`};
}

function identicalRun(lines, at) {
    const line = lines[at];
    if (line !== lines[at + 1] || line !== lines[at + 2] || !line.endsWith(";")) return null;
    let next = at + 3;
    while (lines[next] === line) next++;
    // The last identical CONST may be the first load of an indexed run.
    if (indexedRun(lines, next - 1)) next--;
    if (next - at < 3) return null;
    const indent = line.match(/^ */)[0];
    return {next, body:at, end:at + 1, indent, header:`${indent}UNROLL! _ IN 0..${next - at} {`};
}

function foldUnroll(source, bytes) {
    const lines = source.split("\n"), folded = [];
    let from = 0;
    for (let i = 0; i < lines.length; ++i) {
        // Only CALL is legal inside a BATCH.
        if (lines[i].endsWith("BATCH {")) {
            while (lines[i + 1]?.endsWith(";")) i++;
            continue;
        }
        const run = indexedRun(lines, i) ?? identicalRun(lines, i);
        if (!run) continue;
        for (; from < i; from++) folded.push(lines[from]);
        folded.push(run.header);
        for (let j = run.body; j < run.end; j++) folded.push("  " + lines[j]);
        folded.push(run.indent + "}");
        from = run.next;
        i = from - 1;
    }
    if (!from) return source;
    for (; from < lines.length; from++) folded.push(lines[from]);
    const candidate = folded.join("\n");
    return sameEncoding(candidate, bytes) ? candidate : source;
}

function sameEncoding(source, bytes) {
    try {
        const rebuilt = assemble(source);
        return rebuilt.length === bytes.length && rebuilt.every((b, i) => b === bytes[i]);
    } catch (error) {
        if (!(error instanceof AssemblyError)) throw error;
        return false;
    }
}

export function disassemble(bytes, leafVersion = REGISTER_LEAF, {foldUnrolls = true} = {}) {
    if (!(bytes instanceof Uint8Array)) throw new TypeError("Expected a Uint8Array.");
    if (bytes.length > MAX_PROGRAM) invalid("Program exceeds the physical witness limit.");
    if (leafVersion !== REGISTER_LEAF) invalid("Expected Register Script leaf 0xda.");
    const source = disassembleDeque(bytes);
    return foldUnrolls ? foldUnroll(source, bytes) : source;
}

function uleb(value) {
    const bytes = [];
    while (value >= 128) {
        bytes.push(128 + value % 128);
        value = Math.floor(value / 128);
    }
    bytes.push(value);
    return bytes;
}

function readUleb(reader) {
    let n = 0;
    for (let shift = 0; shift <= 28; shift += 7) {
        const byte = reader.byte();
        if (shift === 28 && byte > 15) reader.fail("ULEB128 exceeds uint32.");
        n += (byte & 127) * 2 ** shift;
        if (byte < 128) {
            if (shift && !byte) reader.fail("Nonminimal ULEB128.");
            return n;
        }
    }
    reader.fail("ULEB128 exceeds uint32.");
}

// CALL and indexed memory instructions share cursor fields. Selector zero identifies literals.
function encodeCursor(token, cursorBanks, bank) {
    const match = /^c(0|[1-9]\d*)(?:([+-]?=)(\d+))?$/i.exec(token);
    if (!match) invalid("Use a cursor such as c0, c0+=1, c0-=1 or c0=17.");
    const id = integer(match[1], 0, 254);
    if (id >= cursorBanks.length) invalid(`Undeclared cursor c${id}.`);
    if (bank !== undefined && cursorBanks[id] !== bank) invalid(`Cursor c${id} belongs to m${cursorBanks[id]}.`);
    if (match[2] === "=") return [...uleb(2 * id + 2), ...uleb(integer(match[3], 0, 0xffffffff))];
    const negative = match[2] === "-=";
    const distance = integer(match[3] ?? "0", 0, negative ? 2147483648 : 2147483647);
    return [...uleb(2 * id + 1), ...uleb(distance && negative ? distance * 2 - 1 : distance * 2)];
}

function decodeCursor(reader, selector, bank) {
    const id = Math.floor((selector - 1) / 2);
    const {cursorBanks} = reader.deque;
    if (!selector || id >= cursorBanks.length) reader.fail("Invalid cursor selector.");
    if (bank !== undefined && cursorBanks[id] !== bank) reader.fail(`Cursor c${id} belongs to m${cursorBanks[id]}.`);
    const n = readUleb(reader);
    if (selector % 2 === 0) return `c${id}=${n}`;
    const delta = n % 2 ? "-=" + (n + 1) / 2 : "+=" + n / 2;
    return `c${id}${n ? delta : ""}`;
}

function encodeAge(token, looping, cursorBanks, bank) {
    if (/^c/i.test(token)) return [0xf8, ...encodeCursor(token, cursorBanks, bank)];
    if (/^r\d+$/i.test(token)) return [0xc0 + register(token, false)];
    const indexed = /^(?:i(?:\+(\d+))?|(\d+)-i|2i(?:\+(\d+))?)$/i.exec(token);
    if (indexed) {
        if (!looping) invalid("Indexed BREAD requires a loop ordinal.");
        if (indexed[2] !== undefined) return [0x80 + integer(indexed[2], 0, 63)];
        if (token.toLowerCase().startsWith("2i")) return [0xd0 + integer(indexed[3] ?? "0", 0, 31)];
        return [0x40 + integer(indexed[1] ?? "0", 0, 63)];
    }
    const extended = token.toLowerCase().startsWith("long:");
    const value = integer(extended ? token.slice(5) : token, 0, 0xffffffff);
    if (extended || value > 2111) return [0xff, ...uleb(value)];
    if (value < 64) return [value];
    return [0xf0 + (value & 7), (value - 64) >> 3];
}

function decodeAge(reader, looping, bank) {
    const n = reader.byte();
    if (n < 64) return n;
    if (n >= 0xf0 && n <= 0xf7) return 64 + (n - 0xf0) + 8 * reader.byte();
    if (n === 0xf8) return decodeCursor(reader, readUleb(reader), bank);
    if (n === 0xff) {
        const value = readUleb(reader);
        return value <= 2111 ? `long:${value}` : value;
    }
    if (n >= 0xc0 && n <= 0xce) return `r${n - 0xc0}`;
    if (!looping) reader.fail("Indexed BREAD requires a loop ordinal.");
    if (n < 0x80) return n === 0x40 ? "i" : `i+${n - 0x40}`;
    if (n < 0xc0) return `${n - 0x80}-i`;
    if (n >= 0xd0 && n < 0xf0) return n === 0xd0 ? "2i" : `2i+${n - 0xd0}`;
    reader.fail("Unknown BREAD age.");
}

function directoryId(token, prefix, limit) {
    if (token[0]?.toLowerCase() !== prefix || !/^(0|[1-9]\d*)$/.test(token.slice(1)))
        invalid(`Expected an ID from ${prefix}0 through ${prefix}${limit}.`);
    return integer(token.slice(1), 0, limit);
}

function encodeDequeInstruction(name, tokens, looping, out, context) {
    if (name === "BWRITE") {
        const id = directoryId(tokens.take("memory region"), "m", 63);
        requireRegion(context, id);
        const age = encodeAge(tokens.take("age"), looping, context.cursorBanks, id);
        const src = register(tokens.take("source register"), false);
        out.push(0xb0 + src, 0xa6, id, ...age);
        return;
    }
    const op = BANK_OPS.indexOf(name);
    const first = tokens.take("operand");
    const second = tokens.take("operand");
    const append = op === 1 || op === 2 || name === "PUSHFRONT";
    const dst = register(append ? second : first, false);
    const token = append ? first : second;
    const extended = token.toLowerCase().startsWith("long:");
    const id = directoryId(extended ? token.slice(5) : token, "m", 63);
    requireRegion(context, id);
    out.push(0xb0 + dst);
    if (name === "PUSHFRONT") out.push(0xa2, 64 + id);
    else if (id >= 16 || extended) out.push(0xa0 + op, id);
    else out.push(0x40 + 16 * op + id);
    if (!op) out.push(...encodeAge(tokens.take("age"), looping, context.cursorBanks, id));
}

function decodeDequeInstruction(reader, kind, dst, looping) {
    if (dst === 15) reader.fail("Deque instructions require a named register.");
    const extended = kind >= 0xa0;
    const op = extended ? kind - 0xa0 : (kind - 0x40) >> 4;
    const id = extended ? reader.byte() : kind & 15;
    if (op === 2 && id >= 64 && id < 128) return `PUSHFRONT m${id - 64} r${dst}`;
    if (id >= 64) reader.fail("Memory region ID exceeds 63.");
    if (op === 6) return `BWRITE m${id} ${decodeAge(reader, looping, id)} r${dst}`;
    const bank = extended && id < 16 ? `long:m${id}` : `m${id}`;
    const args = op === 1 || op === 2 ? `${bank} r${dst}` : `r${dst} ${bank}`;
    return BANK_OPS[op] + " " + args + (op === 0 ? " " + decodeAge(reader, looping, id) : "");
}

// A bare label names an entire byte range. Numeric properties can also
// supply either of the two immediates in the ordinary offset/length form.
function programRange(record, labels) {
    const {args, line} = record;
    function fail(detail) { throw new AssemblyError(line, detail); }
    function label(name) {
        const target = labels.get(name);
        if (!target) fail(`Undefined label ${name}.`);
        return target;
    }
    function number(token) {
        const field = /^(@[A-Za-z]\w*)\.(start|end|length)$/.exec(token);
        if (field) return label(field[1])[field[2]];
        if (!/^(?:\d+|0x[\da-f]+)$/i.test(token) || !Number.isSafeInteger(Number(token)))
            fail(`Invalid program range operand "${token}".`);
        return Number(token);
    }
    const span = /^(@[A-Za-z]\w*)(?:\[([^.]*)\.\.([^.]*)\])?$/.exec(args[3]);
    if (!span) {
        if (!args[4]) fail("Use a label or a program offset and length.");
        return {start:number(args[3]), length:number(args[4])};
    }
    const target = label(span[1]);
    if (span[2] !== undefined && args[4]) fail("A byte range already specifies the length.");
    const lo = span[2] ? number(span[2]) : 0;
    const hi = args[4] ? number(args[4]) : span[3] ? number(span[3]) : target.length;
    return {start:target.start + lo, length:hi - lo, outside:hi > target.length};
}

function checkLayout({label, field, comparison, expected, line}, labels, programLength) {
    const span = label ? labels.get(label) : {start:0, end:programLength, length:programLength};
    if (!span) throw new AssemblyError(line, `Undefined label ${label}.`);
    // A half-open span ending at a page boundary never touches the next page.
    const actual = field !== "pages" ? span[field] : span.length === 0 ? 0 :
        Math.ceil(span.end / PAGE_BYTES) - Math.floor(span.start / PAGE_BYTES);
    const ok = {
        "==": actual === expected, "!=": actual !== expected,
        "<=": actual <= expected, ">=": actual >= expected,
        "<": actual < expected, ">": actual > expected,
    }[comparison];
    if (!ok) throw new AssemblyError(line,
        `ASSERT! ${label ?? "PROGRAM"}.${field} ${comparison} ${expected} failed (actual ${actual}).`);
}

function assembleDeque(records, assertions, lineBytes, mapBytes) {
    const labels = new Map();
    if (records.some(({codeBlocks, args}) => codeBlocks || args.some(arg => arg.startsWith("@"))))
        records = resolveLabels(records, labels);
    const bytes = encodeDeque(records, lineBytes, mapBytes);
    for (const assertion of assertions) checkLayout(assertion, labels, bytes.length);
    return bytes;
}

function resolveLabels(records, labels) {
    const references = [];
    function define(name, line, first, end, payload) {
        if (!/^@[A-Za-z]\w*$/.test(name)) throw new AssemblyError(line, "Invalid program label.");
        if (labels.has(name)) throw new AssemblyError(line, `Duplicate label ${name}.`);
        labels.set(name, {first, endIndex:end, payload, line});
    }
    const resolved = records.map((record, index) => {
        const {op, args, line, codeBlocks} = record;
        for (const block of codeBlocks ?? []) define(block.name, block.line, index, block.end);
        if (op === "CONST" && args.length === 4 && args[2].toUpperCase() === "AS") {
            define(args[3], line, index, index + 1, (args[1].length - 2) / 2);
            return {...record, args: args.slice(0, 2)};
        }
        if (op === "SLICE" && args[2].toUpperCase() === "PROGRAM" && args.some(arg => arg.startsWith("@"))) {
            references.push(index);
            return {...record, args: [...args.slice(0, 3), "0", "1", "1"]};
        }
        return record;
    });

    // Start short. Widening can grow enclosing headers and move even
    // earlier targets when a routine length gains a directory byte.
    const offsets = new Uint32Array(records.length + 1);
    let widened;
    do {
        offsets.fill(0);
        const bytes = encodeDeque(resolved, offsets);
        offsets[records.length] = bytes.length;
        for (let i = records.length - 1; i >= 0; i--) offsets[i] = offsets[i + 1] - offsets[i];
        for (const target of labels.values()) {
            target.end = offsets[target.endIndex];
            target.start = target.payload === undefined ? offsets[target.first] : target.end - target.payload;
            target.length = target.end - target.start;
            if (target.payload === undefined && !target.length)
                throw new AssemblyError(target.line, "A labeled block must contain encoded bytes.");
        }
        widened = false;
        for (const index of references) {
            const {start, length} = programRange(records[index], labels);
            const args = resolved[index].args;
            if (args[3] === "0" && Math.max(start, length) > 255) {
                args[3] = "256";
                widened = true;
            }
        }
    } while (widened);

    // Only the final layout determines whether a requested range fits.
    for (const index of references) {
        const {start, length, outside} = programRange(records[index], labels);
        if (outside || length < 1 || length > 520)
            throw new AssemblyError(records[index].line, "Select 1–520 bytes within the labeled range.");
        const args = resolved[index].args;
        args[3] = String(start);
        args[4] = args[5] = String(length);
    }
    return resolved;
}

function encodeDeque(records, lineBytes, mapBytes) {
    if (records[0].op === "RAW!") return assembleBody(records, lineBytes);
    const directory = [], routines = [], bodies = [], cursorBanks = [];
    const banks = records.filter(record => memoryDeclarations.includes(record.op));
    const hasBudget = records[0].op === "BUDGET";
    let bankBytes = 0;
    function emit(record, bytes) {
        directory.push(...bytes);
        mapBytes?.(record, bytes.length);
    }
    let main;
    for (const [index, record] of records.entries()) {
        if (record.op === "ROUTINE") routines.push(index);
        if (record.op === "MAIN") main = index;
    }
    const short = banks.length < 8 && routines.length < 8 && !(banks.length === 7 && routines.length === 7);
    const counts = short ? banks.length + 8 * routines.length : 63 + banks.length;
    emit(records[0], [counts | (hasBudget ? 0x80 : 0)]);
    if (hasBudget) {
        const {args, line} = records[0];
        const amount = /^(\d+)CU$/i.exec(args[0]);
        if (args.length !== 1 || !amount || Number(amount[1]) > 4000000)
            throw new AssemblyError(line, "Use BUDGET with an amount from 0CU through 4000000CU.");
        emit(records[0], uleb(Number(amount[1])));
    }
    if (!short) emit(records[routines[0] ?? main], [routines.length]);
    for (const [id, bank] of banks.entries()) {
        const {op, args, line, cursorCount = 0} = bank;
        const filled = op === "FILL";
        const [type, slot] = filled ? args.slice(1) : args;
        const variable = /^bytes(\d+)\*$/i.exec(type);
        const fixed = /^u(\d+)$/i.exec(type);
        const width = variable ? Number(variable[1]) : Number(fixed?.[1]) / 8;
        if (!Number.isInteger(width) || width < 1 || width > 520)
            throw new AssemblyError(line, "Use u8 through u4160 in eight-bit steps, or bytes1* through bytes520*.");
        if (filled && args[0] !== (variable ? 'z""' : "0"))
            throw new AssemblyError(line, variable ? 'Use FILL(z"") with a variable-width type.' : "Use FILL(0) with a fixed-width type.");
        const capacity = Number(slot.slice(slot.indexOf("[") + 1, -1));
        bankBytes += (width + (variable ? 2 : 0)) * capacity;
        if (!capacity || bankBytes > 520000)
            throw new AssemblyError(line, "Invalid memory region dimensions or total storage exceeds 520,000 bytes.");
        for (let i = 0; i < cursorCount; ++i) cursorBanks.push(id);
        const code = width + (variable ? 520 : 0) + (filled ? 2048 : 0) + cursorCount * 4096;
        emit(bank, [...uleb(code), ...uleb(capacity)]);
    }
    const signatures = routines.map(index => records[index].signature);
    const sections = [...routines, main];
    let length = 0;
    for (const [i, index] of sections.entries()) {
        const routine = index !== main;
        if (routine && records[index].args.length === 2) {
            emit(records[index], encodeDescriptor(0, signatures[i]));
            continue;
        }
        const body = assembleBody(records, lineBytes, index + 1, sections[i + 1] ?? records.length,
            {routine, signatures, cursorBanks, bankCount: banks.length || 1});
        if (routine) {
            if (!body.length) throw new AssemblyError(records[index].line, "A routine body must be nonempty.");
            emit(records[index], encodeDescriptor(body.length, signatures[i]));
        }
        length += body.length;
        if (length + directory.length > MAX_PROGRAM)
            throw new AssemblyError(records[index].line, "Program exceeds the physical witness limit.");
        bodies.push(body);
    }
    const bytes = new Uint8Array(directory.length + length);
    bytes.set(directory);
    let at = directory.length;
    for (const body of bodies) { bytes.set(body, at); at += body.length; }
    return bytes;
}

// Find the statement containing a byte. Climb out of arms and loops
// until the entire requested range fits in one list of sibling statements.
function coveringStatement(statements, offset, start, end) {
    let low = 0, high = statements.length;
    while (low < high) {
        const mid = (low + high) >>> 1;
        if (statements[mid].start <= offset) low = mid + 1;
        else high = mid;
    }
    let target = statements[low - 1];
    while (target && (start < target.scope.start || end > target.scope.end)) target = target.scope.parent;
    return target;
}

function labelSlices(bytes, lines, statements, slices) {
    const blocks = [];
    // Overlapping groups of siblings share one label. Reads within a
    // child scope can still have their own nested block or literal label.
    for (const slice of [...slices].sort((a, b) => a.start - b.start)) {
        const {start, length} = slice;
        const end = start + length;
        const first = coveringStatement(statements, start, start, end);
        if (!first) continue; // Directory, multiple bodies or outside the program.
        let block = first.scope.lastBlock;
        if (block && end <= block.end) {
            slice.target = block;
            continue;
        }
        if (first.payload && start >= first.payload.start && end <= first.payload.end) {
            slice.target = first.payload;
            continue;
        }
        const last = coveringStatement(statements, end - 1, start, end);
        if (!block || first.start >= block.end) {
            block = {start:first.start, line:first.line, end:last.end, after:last.after};
            first.scope.lastBlock = block;
            blocks.push(block);
        } else if (last.end > block.end) {
            block.end = last.end;
            block.after = last.after;
        }
        slice.target = block;
    }

    const labeled = lines.slice();
    let count = 0, mayShrink = false;
    for (const {line, start, length, target} of slices) {
        if (!target) continue;
        if (!target.name) {
            target.name = `@label_${++count}`;
            if (target.after === undefined)
                labeled[target.line] = lines[target.line].slice(0, -1) + ` AS ${target.name};`;
        }
        const lo = start - target.start, hi = lo + length;
        const range = !lo && start + length === target.end ? "" : `[${lo}..${hi}]`;
        labeled[line] = lines[line].replace(`PROGRAM ${start} ${length};`, `PROGRAM ${target.name}${range};`);
        if (start > 255 || length > 255) mayShrink = true;
    }
    // Indent enclosing blocks first, even if a child was referenced earlier.
    for (const {line, after, name} of blocks.sort((a, b) => a.line - b.line)) {
        const indent = labeled[line].match(/^ */)[0];
        for (let i = line; i < after; i++) labeled[i] = "  " + labeled[i];
        labeled[line] = `${indent}CODEBLOCK! ${name} {\n` + labeled[line];
        labeled[after - 1] += `\n${indent}}`;
    }
    const source = labeled.join("\n");
    // A wide slice can itself push a label or length beyond 255. The
    // shortest layout might then give different bytes or a shorter span.
    if (mayShrink && !sameEncoding(source, bytes)) return lines.join("\n");
    return source;
}

// Scheduling observes the end of each contiguous instruction read. It
// needs physical byte positions even for calls inside a batch and copies
// that disassembly would display as a single UNROLL! block.
export function scanProgramReads(bytes, event = () => {}) {
    if (!(bytes instanceof Uint8Array) || !bytes.length || bytes.length > MAX_PROGRAM)
        invalid("Expected a decoded program of 1 to 4,000,000 bytes.");
    return disassembleDeque(bytes, null, event);
}

function disassembleDeque(bytes, sourceAt = null, event = null) {
    const reader = new Reader(bytes);
    const header = reader.byte(), counts = header & 0x7f;
    const cu = header & 0x80 ? readUleb(reader) : null;
    if (cu !== null && cu > 4000000) reader.fail("Contribution exceeds the block compute limit.");
    const banks = counts < 63 ? counts & 7 : counts - 63;
    const count = counts < 63 ? counts >>> 3 : reader.byte();
    if (counts >= 63 && banks < 8 && count < 8 && !(banks === 7 && count === 7))
        reader.fail("Nonminimal program counts.");
    const declarations = [], cursorBanks = [];
    let total = 0;
    for (let i = 0; i < banks; ++i) {
        const descriptor = readUleb(reader), capacity = readUleb(reader);
        const cursorCount = Math.floor(descriptor / 4096), word = descriptor % 4096;
        if (cursorBanks.length + cursorCount > 255) reader.fail("More than 255 cursors.");
        const filled = word >= 2048, code = filled ? word - 2048 : word;
        const variable = code > 520;
        const width = variable ? code - 520 : code;
        total += capacity * (width + (variable ? 2 : 0));
        if (!width || width > 520 || !capacity || total > 520000) reader.fail("Invalid memory region dimensions.");
        const init = filled ? (variable ? 'FILL(z"")' : "FILL(0)") : "EMPTY";
        const type = variable ? `bytes${width}*` : `u${width * 8}`;
        const names = [];
        for (let j = 0; j < cursorCount; ++j) {
            names.push("c" + cursorBanks.length);
            cursorBanks.push(i);
        }
        const clause = cursorCount ? ` CURSORS(${names.join(", ")})` : "";
        declarations.push(`${init} ${type} m${i}[${capacity}]${clause};`);
    }
    const signatures = Array.from({length: count}, () => ({descriptor:reader.pos, ...decodeDescriptor(reader)}));
    if (count && !signatures[0].size) reader.fail("Empty routine: the first ID cannot inherit a body.");
    if (signatures.reduce((n, sig) => n + sig.size, 0) > reader.end - reader.pos)
        reader.fail("Truncated routine body.");
    const lines = cu === null ? [] : [`BUDGET ${cu}CU;`];
    lines.push(...declarations);
    const checking = Boolean(sourceAt || event);
    const context = {signatures, cursorBanks, bankCount:banks || 1, checking, sourceAt, data:event ? null : [], event,
        statements: checking ? null : [], slices: checking ? null : []};
    for (const [id, {size, arity, returns}] of signatures.entries()) {
        if (event) {
            signatures[id].start = size ? reader.pos : signatures[id - 1].start;
            signatures[id].end = reader.pos + size;
        }
        const params = Array.from({length: arity}, (_, i) => "r" + i);
        const results = [];
        for (let i = 0; i < 15; i++) if (returns & (1 << i)) results.push("r" + i);
        const declaration = `ROUTINE f${id}(${params.join(", ")}) RETURNS (${results.join(", ")})`;
        if (!size) {
            lines.push(`${declaration} = f${id - 1};`);
            continue;
        }
        const body = reader.child(size);
        body.deque = {...context, routine: true, caller: id};
        lines.push(declaration + " {");
        try {
            decodeBlock(body, lines, 1, 0, 0);
        } catch (error) {
            if (checking || !(error instanceof Reserved)) throw error;
            // A routine marker stops the whole scan. Later bodies may be arbitrary bytes.
            return `# SUCCESS in routine f${id} at byte ${error.offset}
RAW! ${hex(bytes)};`;
        }
        lines.push("}");
    }
    lines.push("MAIN {");
    const mainLine = lines.length;
    const start = reader.pos;
    reader.deque = {...context, routine: false, caller: count};
    try {
        decodeBlock(reader, lines, 1, 0, 0);
    } catch (error) {
        if (checking || !(error instanceof Reserved)) throw error;
        // Preserve the whole main, as the marker may occur inside a counted body.
        lines.length = mainLine;
        return lines.join("\n") + `\n  RAW! ${hex(bytes.subarray(start))}; # SUCCESS at byte ${error.offset}\n}`;
    }
    if (event) return {signatures, mainStart:start};
    if (checking) return context.data;
    lines.push("}");
    return context.slices.length ? labelSlices(bytes, lines, context.statements, context.slices) : lines.join("\n");
}

function encodeDescriptor(size, {arity, returns}) {
    if (!returns && arity < 15) return uleb(size * 16 + arity);
    const result = uleb(size * 16 + 15);
    const count = 32 - Math.clz32(returns);
    if (count < 15 && returns === (1 << count) - 1) result.push(count * 16 + arity);
    else result.push(240 + arity, returns & 255, returns >>> 8);
    return result;
}

function decodeDescriptor(reader) {
    const field = readUleb(reader), size = field >>> 4;
    if ((field & 15) < 15) return {size, arity: field & 15, returns: 0};
    const extra = reader.byte(), arity = extra & 15, count = extra >>> 4;
    if (!count && arity < 15) reader.fail("Nonminimal routine descriptor.");
    let returns = (1 << count) - 1;
    if (count === 15) {
        returns = reader.byte() | reader.byte() << 8;
        if (returns > 0x7fff) reader.fail("Register r15 cannot be returned.");
        if (returns < 0x7fff && !(returns & (returns + 1))) reader.fail("Nonminimal return mask.");
    }
    return {size, arity, returns};
}

function encodeCall(tokens, context, out, batch) {
    const id = directoryId(tokens.take("routine ID"), "f", 254);
    const signature = context.signatures[id];
    if (!signature) invalid("CALL references an undeclared routine.");
    const enter = signature.arity ? "ARGS" : "EXEC";
    if (tokens.take(enter).toUpperCase() !== enter) invalid(`Expected ${enter} for f${id}.`);
    const header = out.length;
    if (!batch) out.push(0x5c);
    out.push(id);
    for (let i = 0; i < signature.arity; i++) {
        const arg = tokens.take("literal or cursor");
        if (arg.toLowerCase().startsWith("0x")) {
            const value = literal(arg, 520);
            out.push(0, ...uleb(value.length), ...value);
        } else {
            out.push(...encodeCursor(arg, context.cursorBanks));
        }
    }
    const mode = tokens.take("CLOBBER or RESTORE").toUpperCase();
    if (mode === "RESTORE") {
        if (batch || context.routine) invalid("RESTORE requires a standalone CALL in MAIN.");
        out[header] = 0x5e;
    } else if (mode !== "CLOBBER") invalid("End CALL with CLOBBER or RESTORE.");
    tokens.end();
}

function decodeCall(reader, id, restore, offset, batchStart) {
    const signature = reader.deque.signatures[id];
    if (!signature) reader.fail("CALL references an undeclared routine.");
    const words = ["CALL", "f" + id, signature.arity ? "ARGS" : "EXEC"];
    for (let i = 0; i < signature.arity; i++) {
        const selector = readUleb(reader);
        if (selector) words.push(decodeCursor(reader, selector));
        else {
            const size = readUleb(reader);
            if (size > 520) reader.fail("CALL literal exceeds 520 bytes.");
            words.push(hex(reader.take(size)));
        }
    }
    // The caller is the first ID of its body. All earlier IDs resolve to earlier bodies.
    if (id >= reader.deque.caller) throw new Reserved(offset);
    reader.deque.event?.({kind:"call", at:reader.pos, id, batchStart});
    words.push(restore ? "RESTORE" : "CLOBBER");
    return words.join(" ") + ";";
}

// Assembly notation for register leaves. The C VM owns execution.
const MAX_PROGRAM = 4_000_000;
const REGISTER_LEAF = 0xda;
const BANK_OPS = ["BREAD", "WRITE", "PUSH", "POP", "POPFRONT", "COUNT"];
const BASE = new Map();
const POLICY = new Map();
const NAMES = new Map();

function define(family, number, name, destination, fields) {
    const spec = {family, number, name, destination, fields: fields ? fields.split(" ") : []};
    (family === 11 ? POLICY : BASE).set(number, spec);
    NAMES.set(name, spec);
}

for (const [number, name, fields] of [
    [0, "READ", "readLength"], [1, "HASH", "digestWidth vector"],
    [3, "SLICE", "slice immediate immediate immediate"], [4, "JOIN_BITS", "src src immediate immediate"],
    [6, "JOIN", "vector"], [7, "PATH", "src src pathMode widths node"],
    [9, "DIGITS", "src immediate immediate immediate"], [10, "SUM_ABS", "src immediate immediate"],
    [12, "VERIFY_EQUAL", "rhs"], [13, "SIGHASH", "hashType"],
    [14, "CHAIN", "src src immediate widths vector"]
]) define(number, number, name, name === "VERIFY_EQUAL" ? "register" : "destination", fields);

for (const [number, name, fields] of [
    [0, "CONST", "literal"], [1, "ARG", ""], [2, "EQUAL", "src src"], [3, "TRUTH", "src"],
    [4, "ADD", "src src"], [5, "SUB", "src src"], [6, "NUMEQUAL", "src src"], [7, "LT", "src src"],
    [8, "BOOLAND", "src src"], [9, "BOOLOR", "src src"], [10, "NOT", "src"], [11, "SIZE", "src"],
    [14, "HASH256", "src"],
    [21, "MOVE", "src"], [22, "DEPTH", ""], [23, "PEEK", "src"], [24, "TAKE", "src"],
    [26, "FROMALT", ""], [32, "MUL", "dest src src"], [36, "BIP340SCHNORR", "src src src"],
    [37, "XOR", "src src"], [38, "AND", "src src"], [39, "OR", "src src"],
    [40, "INVERT", "src"], [41, "BYTEREV", "src"], [42, "LOAD32", ""],
    [43, "LOADCOMPACT", ""], [44, "PACKCOMPACT", "src"],
    [45, "UNPACK", "src wordFormat"], [46, "PACK", "src wordFormat"]
]) define(11, number, name, "destination", fields);

const legacyHashes = new Map([[12, "RIPEMD160"], [13, "SHA1"], [15, "HASH160"]]);
for (const [number, name] of legacyHashes) define(11, number, name, "destination", "src");
export const legacyHashInstructions = [...legacyHashes.values()];

for (const [number, name, fields] of [
    [17, "TIMELOCK ABS_HEIGHT", "src"], [18, "TIMELOCK REL_BLOCKS", "src"], [19, "VERIFY", "src"],
    [25, "TOALT", "src"], [27, "SIGSITE", "site"], [28, "TIMELOCK ABS_TIME", "src"],
    [29, "TIMELOCK REL_TIME512", "src"], [35, "LOADCURVE", "curve"]
]) define(11, number, name, null, fields);

export const dequeInstructions = [...BANK_OPS, "BANKS", "BUDGET", "ROUTINE", "MAIN", "CALL", "BATCH", "INVOKE"];
export const instructionNames = [...NAMES.keys(), ...dequeInstructions, "REPEAT", "IF", "ELSE", "END", "RAW"];
const SIGHASH = new Map([[0, "DEFAULT"], [1, "ALL"], [2, "NONE"], [3, "SINGLE"],
    [129, "ALL|ANYONECANPAY"], [130, "NONE|ANYONECANPAY"], [131, "SINGLE|ANYONECANPAY"]]);
const SLICE = ["bits", "bits[i]", "bytes", "bytes[i]"];

// The editor reads the same operand grammar used to encode instructions.
export function operandGrammar(name) {
    if (name === "BREAD") return ["register", "bank", "age"];
    if (name === "PUSH" || name === "WRITE") return ["bank", "register"];
    if (BANK_OPS.includes(name)) return ["register", "bank"];
    if (name === "CALL") return ["routine"];
    if (name === "BATCH") return ["lastOrdinal", "arityTable", "cursorTable"];
    if (name === "INVOKE") return ["routine", "argument"];
    if (name === "BANKS") return ["declaration"];
    if (name === "BUDGET") return ["computeUnits"];
    const spec = NAMES.get(name);
    if (!spec) return [];
    return spec.destination ? [spec.destination, ...spec.fields] : [...spec.fields];
}
export const sighashNames = [...SIGHASH.values()];
export const sliceModes = [...SLICE];
export const wordFormats = ["scriptnum", "ule", "ube"];

export class AssemblyError extends Error {
    constructor(line, detail) {
        super(`Line ${line}: ${detail}`);
        this.name = "AssemblyError";
        this.line = line;
    }
}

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

function register(token, allowStack) {
    if (allowStack && token.toLowerCase() === "stack") return 15;
    const match = /^r(\d+)$/i.exec(token);
    if (!match) invalid(`Expected r0 through r14${allowStack ? " or stack" : ""}, received "${token}".`);
    return integer(match[1], 0, 14);
}

function source(token, looping, deque) {
    const bank = /^q(\d+)\[(\d+|i|oldest\+i)\]$/i.exec(token);
    if (bank) {
        if (!deque) invalid("A bank source requires a deque leaf.");
        const id = integer(bank[1], 0, 7);
        const age = bank[2].toLowerCase();
        if ((age === "i" || age === "oldest+i") && !looping)
            invalid("An indexed bank source requires a loop ordinal.");
        return 0x40 + 8 * id + (age === "i" ? 6 : age === "oldest+i" ? 7 : integer(age, 0, 5));
    }
    if (token.toLowerCase() === "i") {
        if (!looping) invalid("The ordinal i requires an enclosing REPEAT.");
        return 48;
    }
    const constant = /^([bz])(\d+)$/i.exec(token);
    if (constant) return (constant[1].toLowerCase() === "b" ? 16 : 32) + integer(constant[2], 0, 15);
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
    get more() { return this.pos < this.words.length; }
    end() { if (this.more) invalid(`Unexpected operand "${this.words[this.pos]}".`); }
}

function encodeField(type, tokens, looping, out, deque) {
    if (type === "vector") {
        const segments = [];
        let expanded = 0;
        while (tokens.more) {
            const token = tokens.take("segment");
            const pop = /^pop:(\d+)$/i.exec(token);
            const count = pop ? integer(pop[1], 1, 64) : 1;
            expanded += count;
            if (expanded > 64) invalid("A vector expands to at most 64 segments.");
            segments.push(pop ? 127 + count : source(token, looping, deque));
        }
        out.push(segments.length, ...segments);
        return;
    }
    const token = tokens.take(type);
    switch (type) {
    case "dest": out.push(register(token, true)); break;
    case "src": out.push(source(token, looping, deque)); break;
    case "site":
        if (token.toLowerCase() !== "here") out.push(source(token, looping, deque));
        else if (tokens.more) out.push(254, register(tokens.take("register"), false));
        else out.push(255);
        break;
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
            out.push(255, data.length, ...data);
        }
        break;
    case "literal": {
        const data = literal(token, 520);
        out.push(...compact(data.length), ...data);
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
        const name = token.toUpperCase();
        const value = [...SIGHASH].find(([, label]) => label === name)?.[0] ??
            (/^(\d+|0x[\da-f]+)$/i.test(token) ? integer(token) : -1);
        if (!SIGHASH.has(value)) invalid("Use DEFAULT, ALL, NONE, SINGLE, or an assigned ANYONECANPAY combination.");
        out.push(value);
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

function encodeInstruction(name, tokens, looping, out, deque) {
    if (BANK_OPS.includes(name) || name === "CALL") {
        if (!deque) invalid(`${name} requires a deque leaf.`);
        return encodeDequeInstruction(name, tokens, looping, out, deque);
    }
    if (name === "SIGSITE" && deque?.routine) invalid("SIGSITE is forbidden in a routine.");
    if (deque && legacyHashInstructions.includes(name)) invalid(`${name} is disabled in leaf 0xda.`);
    if (name === "RAW") { append(out, literal(tokens.take("hex bytes"), MAX_PROGRAM)); return; }
    if (name === "TIMELOCK") name += " " + tokens.take("mode").toUpperCase();
    const spec = NAMES.get(name);
    if (!spec) invalid(`Unknown instruction "${name}".`);
    const dst = spec.destination ? register(tokens.take(spec.destination), spec.destination === "destination") : 0;
    out.push(spec.family * 16 + dst);
    if (spec.family === 11) out.push(spec.number);
    for (const field of spec.fields) encodeField(field, tokens, looping, out, deque);
}

function assembleLines(lines, lineBytes, start = 0, end = lines.length, deque = null) {
    const top = {name: "program", body: []};
    const frames = [top];
    let loops = 0;
    let conditionals = 0;
    for (let i = start; i < end; i++) {
        const text = lines[i].split("#", 1)[0].trim();
        if (!text) continue;
        const tokens = new Tokens(text.split(/[\s,]+/));
        const name = tokens.take("instruction").toUpperCase();
        const frame = frames.at(-1);
        const out = frame.otherwise ?? frame.body;
        try {
            if (name === "BATCH") {
                if (!deque || deque.routine || loops === 4)
                    invalid("BATCH requires main and an available REPEAT level.");
                const last = integer(tokens.take("last ordinal"));
                const arities = literal(tokens.take("arity table"), 255);
                const banks = literal(tokens.take("cursor bank table"), 255);
                tokens.end();
                checkBatchTables(deque, arities, banks);
                const payload = [], header = i;
                let closed = false;
                while (++i < end) {
                    const line = lines[i].split("#", 1)[0].trim();
                    if (!line) continue;
                    const record = new Tokens(line.split(/[\s,]+/));
                    const op = record.take("INVOKE or END").toUpperCase();
                    if (op === "END") { record.end(); closed = true; break; }
                    if (op !== "INVOKE") invalid("Expected INVOKE or END inside BATCH.");
                    const start = payload.length;
                    encodeInvocation(record, arities, banks.length, payload);
                    record.end();
                    if (lineBytes) lineBytes[i] = payload.length - start;
                }
                if (!closed) { i = header; invalid("BATCH is missing its END."); }
                if (!payload.length) invalid("A BATCH needs at least one INVOKE.");
                const bytes = [0xb0, 0x3e, last, ...uleb(payload.length), ...arities,
                               ...uleb(banks.length), ...banks];
                if (lineBytes) lineBytes[header] = bytes.length;
                append(out, bytes);
                append(out, payload);
            } else if (name === "REPEAT" || name === "IF") {
                let argument;
                if (name === "REPEAT") {
                    argument = integer(tokens.take("last repeat ordinal"), 0, 255);
                    if (++loops > 4) invalid("Only four REPEAT blocks may nest.");
                } else {
                    argument = source(tokens.take("condition"), loops || deque?.routine, deque);
                    if (++conditionals > 32) invalid("Only 32 IF blocks may nest.");
                }
                frames.push({name, argument, line: i + 1, body: []});
            } else if (name === "ELSE") {
                if (frame.name !== "IF" || frame.otherwise) invalid("ELSE requires an open IF without an ELSE.");
                frame.otherwise = [];
            } else if (name === "END") {
                if (frames.length === 1) invalid("END requires an open IF or REPEAT.");
                frames.pop();
                const outer = frames.at(-1);
                const parent = outer.otherwise ?? outer.body;
                const headerStart = parent.length;
                if (frame.name === "REPEAT") {
                    if (frame.body.length < 1 || frame.body.length > 255)
                        invalid(`REPEAT on line ${frame.line} has ${frame.body.length} body bytes; expected 1 through 255.`);
                    parent.push(0x50, frame.argument, frame.body.length);
                    loops--;
                } else {
                    parent.push(0xb0, 0x14, frame.argument, ...compact(frame.body.length),
                        ...compact(frame.otherwise?.length ?? 0));
                    conditionals--;
                }
                if (lineBytes) lineBytes[frame.line - 1] = parent.length - headerStart;
                append(parent, frame.body);
                if (frame.otherwise) append(parent, frame.otherwise);
            } else {
                const start = out.length;
                encodeInstruction(name, tokens, loops || deque?.routine, out, deque);
                if (lineBytes) lineBytes[i] = out.length - start;
                if (out.length > MAX_PROGRAM) invalid("Program exceeds the 4,000,000-byte witness ceiling.");
            }
            tokens.end();
        } catch (error) {
            throw new AssemblyError(i + 1, error.message);
        }
    }
    if (frames.length > 1) {
        const frame = frames.at(-1);
        throw new AssemblyError(frame.line, `${frame.name} is missing its END.`);
    }
    return Uint8Array.from(top.body);
}

export function assemble(sourceText, leafVersion = REGISTER_LEAF) {
    const lines = sourceText.split(/\r?\n/);
    return leafVersion === REGISTER_LEAF ? assembleDeque(lines) : assembleLines(lines);
}

export function assembleWithMap(sourceText, leafVersion = REGISTER_LEAF) {
    const lines = sourceText.split(/\r?\n/);
    const ends = new Uint32Array(lines.length);
    const bytes = leafVersion === REGISTER_LEAF ? assembleDeque(lines, ends) : assembleLines(lines, ends);
    // Block headers precede their arms in both source and encoded order.
    // ELSE, END, comments and blank lines contribute zero bytes.
    for (let i = 1; i < ends.length; i++) ends[i] += ends[i - 1];
    function sourceLineAt(offset) {
        if (!Number.isInteger(offset) || offset < 0 || offset >= bytes.length) return null;
        let low = 0, high = ends.length;
        while (low < high) {
            const middle = low + Math.floor((high - low) / 2);
            if (ends[middle] <= offset) low = middle + 1;
            else high = middle;
        }
        return low + 1;
    }
    return {bytes, sourceLineAt};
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
    if (value >= 32 && value <= 47) return `z${value - 32}`;
    if (value === 48 && (loops || reader.deque?.routine)) return "i";
    if (reader.deque && value >= 0x40 && value < 0x80) {
        const mode = value & 7;
        if (mode >= 6 && !loops && !reader.deque.routine) reader.fail("Bank source requires a loop ordinal.");
        return `q${(value - 0x40) >> 3}[${mode === 6 ? "i" : mode === 7 ? "oldest+i" : mode}]`;
    }
    reader.fail(`Invalid scalar selector ${hex([value])} in this context.`);
}

class Reserved extends Error {
    constructor(offset) { super("Reserved SUCCESS encoding"); this.offset = offset; }
}

function decodeField(type, reader, loops, offset) {
    const value = type === "literal" ? reader.length() : reader.byte();
    switch (type) {
    case "src": return showSource(value, reader, loops);
    case "site":
        if (value === 254) {
            const dst = reader.byte();
            if (dst >= 15) reader.fail("SIGSITE here requires r0 through r14.");
            return `here r${dst}`;
        }
        return value === 255 ? "here" : showSource(value, reader, loops);
    case "dest":
        if (value > 15) reader.fail("Invalid destination.");
        return value === 15 ? "stack" : `r${value}`;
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
                parts.push(`pop:${selector - 127}`);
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
    case "rhs": return value === 255 ? hex(reader.take(reader.byte())) : showSource(value, reader, loops);
    case "literal":
        if (value > 520) reader.fail("CONST exceeds 520 bytes.");
        return hex(reader.take(value));
    case "hashType":
        if (!SIGHASH.has(value)) reader.fail("Unassigned SIGHASH type.");
        return SIGHASH.get(value);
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

function decodeBlock(reader, lines, indent, loops, conditionals) {
    const emit = text => lines.push("  ".repeat(indent) + text);
    while (reader.pos < reader.end) {
        const start = reader.pos;
        const header = reader.byte();
        const family = header >>> 4;
        const dst = header & 15;
        if (header === 0x50) {
            if (loops === 4) reader.fail("More than four enclosing loops.");
            const lastOrdinal = reader.byte();
            const length = reader.byte();
            if (!length) reader.fail("Invalid REPEAT body size.");
            emit(`REPEAT ${lastOrdinal}`);
            decodeBlock(reader.child(length), lines, indent + 1, loops + 1, conditionals);
            emit("END");
            continue;
        }
        const operation = family === 11 ? reader.byte() : family;
        if (family === 11 && reader.deque) {
            if (operation === 0x3e) {
                if (dst || reader.deque.routine || loops === 4) reader.fail("Invalid BATCH context or header.");
                decodeBatch(reader, lines, indent);
                continue;
            }
            if (operation === 0x3f || (operation >= 0x40 && operation <= 0xa5)) {
                emit(decodeDequeInstruction(reader, operation, dst, loops || reader.deque.routine));
                continue;
            }
            if (operation === 0x1b && reader.deque.routine) reader.fail("SIGSITE is forbidden in a routine.");
        }
        if (family === 11 && operation === 0x14 && dst === 0) {
            if (conditionals === 32) reader.fail("More than 32 enclosing conditionals.");
            const condition = showSource(reader.byte(), reader, loops);
            const yesLength = reader.length();
            const noLength = reader.length();
            const yes = reader.child(yesLength);
            const no = reader.child(noLength);
            emit(`IF ${condition}`);
            decodeBlock(yes, lines, indent + 1, loops, conditionals + 1);
            if (noLength) {
                emit("ELSE");
                decodeBlock(no, lines, indent + 1, loops, conditionals + 1);
            }
            emit("END");
            continue;
        }
        if (family === 11 && (operation === 0x1e || operation === 0x1f) && dst === 0) {
            reader.byte();
            emit(`RAW ${hex(reader.bytes.subarray(start, reader.pos))} # reserved TIMELOCK mode`);
            continue;
        }
        const spec = (family === 11 ? POLICY : BASE).get(operation);
        if (reader.deque && family === 11 && legacyHashes.has(operation))
            reader.fail(`${spec.name} is disabled in leaf 0xda.`);
        if (!spec || (!spec.destination && dst) || (spec.destination === "register" && dst === 15))
            throw new Reserved(start);
        const words = [spec.name];
        if (spec.destination) words.push(dst === 15 ? "stack" : `r${dst}`);
        for (const field of spec.fields) {
            const text = decodeField(field, reader, loops, start);
            if (text) words.push(text);
        }
        emit(words.join(" "));
    }
}

export function disassemble(bytes, leafVersion = REGISTER_LEAF) {
    if (!(bytes instanceof Uint8Array)) throw new TypeError("Expected a Uint8Array.");
    if (bytes.length > MAX_PROGRAM) invalid("Program exceeds the physical witness limit.");
    if (leafVersion === REGISTER_LEAF) return disassembleDeque(bytes);
    const lines = [];
    try {
        decodeBlock(new Reader(bytes), lines, 0, 0, 0);
    } catch (error) {
        if (!(error instanceof Reserved)) throw error;
        // A marker stops the scan even inside a nested body. Later bytes need no grammar.
        return `# Reserved SUCCESS at byte ${error.offset}; the leaf can pass without executing.\nRAW ${hex(bytes)}`;
    }
    return lines.join("\n");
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

function encodeAge(token, looping) {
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
    return extended || value > 63 ? [0xff, ...uleb(value)] : [value];
}

function decodeAge(reader, looping) {
    const n = reader.byte();
    if (n < 64) return n;
    if (n === 0xff) {
        const value = readUleb(reader);
        return value < 64 ? `long:${value}` : value;
    }
    if (n >= 0xc0 && n <= 0xce) return `r${n - 0xc0}`;
    if (!looping) reader.fail("Indexed BREAD requires a loop ordinal.");
    if (n < 0x80) return n === 0x40 ? "i" : `i+${n - 0x40}`;
    if (n < 0xc0) return `${n - 0x80}-i`;
    if (n >= 0xd0 && n < 0xf0) return n === 0xd0 ? "2i" : `2i+${n - 0xd0}`;
    reader.fail("Unknown BREAD age.");
}

function encodeDequeInstruction(name, tokens, looping, out, context) {
    if (name === "CALL") {
        if (context.routine) invalid("CALL is forbidden in a routine.");
        const id = integer(tokens.take("routine ID"), 0, 254);
        if (id >= context.count) invalid("CALL references an undeclared routine.");
        out.push(0xb0, 0x3f, ...uleb(id));
        return;
    }
    const op = BANK_OPS.indexOf(name);
    const first = tokens.take("operand");
    const second = tokens.take("operand");
    const append = op === 1 || op === 2;
    const dst = register(append ? second : first, false);
    const token = append ? first : second;
    const extended = token.toLowerCase().startsWith("long:");
    const id = integer(extended ? token.slice(5) : token, 0, 63);
    out.push(0xb0 + dst);
    if (id >= 16 || extended) out.push(0xa0 + op, id);
    else out.push(0x40 + 16 * op + id);
    if (!op) out.push(...encodeAge(tokens.take("age"), looping));
}

function decodeDequeInstruction(reader, kind, dst, looping) {
    if (kind === 0x3f) {
        if (dst || reader.deque.routine) reader.fail("Invalid CALL context or header.");
        const id = readUleb(reader);
        if (id >= reader.deque.count) reader.fail("CALL references an undeclared routine.");
        return `CALL ${id}`;
    }
    if (dst === 15) reader.fail("Deque instructions require a named register.");
    const extended = kind >= 0xa0;
    const op = extended ? kind - 0xa0 : (kind - 0x40) >> 4;
    const id = extended ? reader.byte() : kind & 15;
    if (id >= 64) reader.fail("Bank ID exceeds 63.");
    const bank = extended && id < 16 ? `long:${id}` : String(id);
    const args = op === 1 || op === 2 ? `${bank} r${dst}` : `r${dst} ${bank}`;
    return BANK_OPS[op] + " " + args + (op === 0 ? " " + decodeAge(reader, looping) : "");
}

function assembleDeque(lines, lineBytes) {
    let directory, headerLine, main, bankCount, bankBytes;
    let budget = null;
    const routines = [];
    let last;
    for (let i = 0; i < lines.length; ++i) {
        const text = lines[i].split("#", 1)[0].trim();
        if (!text) continue;
        const [name, ...args] = text.split(/[\s,]+/);
        try {
            if (name.toUpperCase() === "BUDGET") {
                if (budget !== null || directory) invalid("Declare BUDGET once, before BANKS.");
                const units = /^(\d+)CU$/i.exec(args[0]);
                if (args.length !== 1 || !units) invalid("Use BUDGET followed by a compute amount, such as 763CU.");
                budget = uleb(integer(units[1], 0, 4000000));
                if (lineBytes) lineBytes[i] = 1 + budget.length;
                continue;
            }
            if (!directory) {
                if (name.toUpperCase() === "RAW" && budget === null) {
                    // The debugger uses this form to display malformed committed bytes.
                    for (let j = i + 1; j < lines.length; ++j)
                        if (lines[j].split("#", 1)[0].trim())
                            throw new AssemblyError(j + 1, "Use a solitary RAW for a complete deque leaf.");
                    return assembleLines(lines, lineBytes, i, i + 1);
                }
                if (name.toUpperCase() !== "BANKS") invalid("Start a deque leaf with BANKS.");
                if (args.length > 64) invalid("At most 64 banks can be declared.");
                bankCount = args.length;
                directory = budget === null ? [bankCount] : [0x80 | bankCount, ...budget];
                headerLine = i;
                bankBytes = 0;
                for (const arg of args) {
                    const match = /^(var)?(\d+):(\d+)$/i.exec(arg);
                    if (!match) invalid("Use width:capacity or varWidth:capacity.");
                    const width = integer(match[2], 1, 520);
                    const capacity = integer(match[3], 1, 520000);
                    bankBytes += (width + (match[1] ? 2 : 0)) * capacity;
                    if (bankBytes > 520000) invalid("Declared banks exceed 520,000 bytes.");
                    directory.push(...uleb(width + (match[1] ? 520 : 0)), ...uleb(capacity));
                }
            } else if (["MAIN", "ROUTINE"].includes(name.toUpperCase())) {
                if (main || args.length) invalid("Expected a directory section with no operands before MAIN.");
                if (last) last.end = i;
                last = {start: i + 1, end: lines.length};
                if (name.toUpperCase() === "MAIN") main = last;
                else {
                    if (routines.length === 255) invalid("At most 255 routines can be declared.");
                    routines.push(last);
                }
            } else if (!last) {
                invalid("Expected ROUTINE or MAIN after BANKS.");
            }
        } catch (error) {
            if (error instanceof AssemblyError) throw error;
            throw new AssemblyError(i + 1, error.message);
        }
    }
    if (!main) throw new AssemblyError(lines.length, "A deque leaf requires BANKS and MAIN sections.");
    directory.push(...uleb(routines.length));
    const bodies = [];
    let length = 0;
    for (const section of [...routines, main]) {
        const routine = section !== main;
        const body = assembleLines(lines, lineBytes, section.start, section.end,
            {routine, count: routines.length, bankCount, bankBytes});
        if (routine) {
            if (!body.length) throw new AssemblyError(section.start, "A routine body must be nonempty.");
            directory.push(...uleb(body.length));
        }
        length += body.length;
        if (length + directory.length > MAX_PROGRAM)
            throw new AssemblyError(section.start, "Program exceeds the physical witness limit.");
        bodies.push(body);
    }
    if (lineBytes) lineBytes[headerLine] = directory.length - (budget === null ? 0 : 1 + budget.length);
    const bytes = new Uint8Array(directory.length + length);
    bytes.set(directory);
    let at = directory.length;
    for (const body of bodies) { bytes.set(body, at); at += body.length; }
    return bytes;
}

function disassembleDeque(bytes) {
    const reader = new Reader(bytes);
    const header = reader.byte(), banks = header & 0x7f;
    const cu = header & 0x80 ? readUleb(reader) : null;
    if (cu !== null && cu > 4000000) reader.fail("Contribution exceeds the block compute limit.");
    if (banks > 64) reader.fail("Too many declared banks.");
    const declarations = [];
    let total = 0;
    for (let i = 0; i < banks; ++i) {
        const code = readUleb(reader), capacity = readUleb(reader);
        const variable = code > 520;
        const width = variable ? code - 520 : code;
        total += capacity * (width + (variable ? 2 : 0));
        if (!width || width > 520 || !capacity || total > 520000) reader.fail("Invalid bank dimensions.");
        declarations.push(`${variable ? "var" : ""}${width}:${capacity}`);
    }
    const count = readUleb(reader);
    if (count > 255) reader.fail("Too many declared routines.");
    const sizes = Array.from({length: count}, () => readUleb(reader));
    const lines = cu === null ? [] : [`BUDGET ${cu}CU`];
    lines.push(["BANKS", ...declarations].join(" "));
    for (const size of sizes) {
        if (!size) reader.fail("Empty routine.");
        const body = reader.child(size);
        body.deque = {routine: true, count};
        lines.push("ROUTINE");
        try {
            decodeBlock(body, lines, 1, 0, 0);
        } catch (error) {
            if (!(error instanceof Reserved)) throw error;
            body.fail("A routine contains a SUCCESS marker.");
        }
    }
    lines.push("MAIN");
    const bodyLines = [];
    const start = reader.pos;
    reader.deque = {routine: false, count, bankCount: banks, bankBytes: total};
    try {
        decodeBlock(reader, bodyLines, 1, 0, 0);
    } catch (error) {
        if (!(error instanceof Reserved)) throw error;
        // Preserve the whole main, as the marker may occur inside a counted body.
        return lines.join("\n") + `\n  RAW ${hex(bytes.subarray(start))} # SUCCESS at byte ${error.offset}`;
    }
    return lines.concat(bodyLines).join("\n");
}

function checkBatchTables(context, arities, cursors) {
    if (arities.length !== context.count || arities.some(n => n > 15))
        invalid("The BATCH needs an arity from 0 through 15 for each routine.");
    if (cursors.length > 255 || cursors.some(bank => bank >= context.bankCount))
        invalid("BATCH cursors must name declared banks.");
    if (context.bankBytes + 4 * cursors.length > 520000)
        invalid("Bank values and BATCH cursors exceed 520,000 bytes.");
}

function encodeInvocation(tokens, arities, cursors, payload) {
    const id = integer(tokens.take("routine ID"), 0, 254);
    if (id >= arities.length) invalid("INVOKE references an undeclared routine.");
    append(payload, uleb(id));
    for (let i = 0; i < arities[id]; ++i) {
        const arg = tokens.take("literal or cursor");
        if (arg.toLowerCase().startsWith("0x")) {
            const value = literal(arg, 520);
            append(payload, [0, ...uleb(value.length), ...value]);
        } else {
            const match = /^c(\d+)(?:([+-])(\d+))?$/i.exec(arg);
            if (!match) invalid("Use a literal or a cursor with a signed age delta, such as c0-1.");
            const cursor = integer(match[1], 0, 254);
            if (cursor >= cursors) invalid("INVOKE references an undeclared cursor.");
            const negative = match[2] === "-";
            const distance = integer(match[3] ?? "0", 0, negative ? 2147483648 : 2147483647);
            const delta = distance && negative ? distance * 2 - 1 : distance * 2;
            append(payload, [cursor + 1, ...uleb(delta)]);
        }
    }
}

function decodeBatch(reader, lines, indent) {
    const last = reader.byte(), size = readUleb(reader);
    const arities = reader.take(reader.deque.count);
    const cursors = reader.take(readUleb(reader));
    try {
        checkBatchTables(reader.deque, arities, cursors);
    } catch (error) { reader.fail(error.message); }
    if (!size) reader.fail("Empty BATCH payload.");
    const data = reader.child(size);
    const pad = "  ".repeat(indent);
    lines.push(`${pad}BATCH ${last} ${hex(arities)} ${hex(cursors)}`);
    while (data.pos < data.end) {
        const id = readUleb(data);
        if (id >= arities.length) data.fail("INVOKE references an undeclared routine.");
        const args = [];
        for (let j = 0; j < arities[id]; ++j) {
            const cursor = data.byte(), n = readUleb(data);
            if (!cursor) {
                if (n > 520) data.fail("INVOKE literal exceeds 520 bytes.");
                args.push(hex(data.take(n)));
            } else {
                if (cursor > cursors.length) data.fail("INVOKE references an undeclared cursor.");
                const delta = n % 2 ? "-" + (Math.floor(n / 2) + 1) : "+" + n / 2;
                args.push(`c${cursor - 1}${n ? delta : ""}`);
            }
        }
        lines.push(pad + "  " + ["INVOKE", id, ...args].join(" "));
    }
    lines.push(pad + "END");
}

// Assembly notation for the published V_REGISTER leaf. The C VM owns execution.
const MAX_PROGRAM = 4_000_000;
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
    [12, "RIPEMD160", "src"], [13, "SHA1", "src"], [14, "HASH256", "src"], [15, "HASH160", "src"],
    [21, "MOVE", "src"], [22, "DEPTH", ""], [23, "PEEK", "src"], [24, "TAKE", "src"],
    [26, "FROMALT", ""], [32, "MUL", "dest src src"], [36, "BIP340SCHNORR", "src src src"],
    [37, "XOR", "src src"], [38, "AND", "src src"], [39, "OR", "src src"],
    [40, "INVERT", "src"], [41, "BYTEREV", "src"], [42, "LOAD32", ""],
    [43, "LOADCOMPACT", ""], [44, "PACKCOMPACT", "src"],
    [45, "UNPACK", "src wordFormat"], [46, "PACK", "src wordFormat"]
]) define(11, number, name, "destination", fields);

for (const [number, name, fields] of [
    [17, "TIMELOCK ABS_HEIGHT", "src"], [18, "TIMELOCK REL_BLOCKS", "src"], [19, "VERIFY", "src"],
    [25, "TOALT", "src"], [27, "SIGSITE", "site"], [28, "TIMELOCK ABS_TIME", "src"],
    [29, "TIMELOCK REL_TIME512", "src"], [35, "LOADCURVE", "curve"]
]) define(11, number, name, null, fields);

export const instructionNames = [...new Set([...NAMES.keys(), "REPEAT", "IF", "ELSE", "END", "RAW"])];
const SIGHASH = new Map([[0, "DEFAULT"], [1, "ALL"], [2, "NONE"], [3, "SINGLE"],
    [129, "ALL|ANYONECANPAY"], [130, "NONE|ANYONECANPAY"], [131, "SINGLE|ANYONECANPAY"]]);
const SLICE = ["bits", "bits[i]", "bytes", "bytes[i]"];

// The editor reads the same operand grammar used to encode instructions.
export function operandGrammar(name) {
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

function source(token, looping) {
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

function encodeField(type, tokens, looping, out) {
    if (type === "vector") {
        const segments = [];
        let expanded = 0;
        while (tokens.more) {
            const token = tokens.take("segment");
            const pop = /^pop:(\d+)$/i.exec(token);
            const count = pop ? integer(pop[1], 1, 64) : 1;
            expanded += count;
            if (expanded > 64) invalid("A vector expands to at most 64 segments.");
            segments.push(pop ? 127 + count : source(token, looping));
        }
        out.push(segments.length, ...segments);
        return;
    }
    const token = tokens.take(type);
    switch (type) {
    case "dest": out.push(register(token, true)); break;
    case "src": out.push(source(token, looping)); break;
    case "site":
        if (token.toLowerCase() !== "here") out.push(source(token, looping));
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
    case "node": out.push(token.toLowerCase() === "witness" ? 255 : source(token, looping)); break;
    case "rhs":
        if (!token.toLowerCase().startsWith("0x")) {
            out.push(source(token, looping));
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
        out.push(flags * 64 + source(tokens.take("source"), looping));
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

function encodeInstruction(name, tokens, looping, out) {
    if (name === "RAW") { append(out, literal(tokens.take("hex bytes"), MAX_PROGRAM)); return; }
    if (name === "TIMELOCK") name += " " + tokens.take("mode").toUpperCase();
    const spec = NAMES.get(name);
    if (!spec) invalid(`Unknown instruction "${name}".`);
    const dst = spec.destination ? register(tokens.take(spec.destination), spec.destination === "destination") : 0;
    out.push(spec.family * 16 + dst);
    if (spec.family === 11) out.push(spec.number);
    for (const field of spec.fields) encodeField(field, tokens, looping, out);
}

function assembleLines(lines, lineBytes) {
    const top = {name: "program", body: []};
    const frames = [top];
    let loops = 0;
    let conditionals = 0;
    for (let i = 0; i < lines.length; i++) {
        const text = lines[i].split("#", 1)[0].trim();
        if (!text) continue;
        const tokens = new Tokens(text.split(/[\s,]+/));
        const name = tokens.take("instruction").toUpperCase();
        const frame = frames.at(-1);
        const out = frame.otherwise ?? frame.body;
        try {
            if (name === "REPEAT" || name === "IF") {
                let argument;
                if (name === "REPEAT") {
                    argument = integer(tokens.take("last repeat ordinal"), 0, 255);
                    if (++loops > 4) invalid("Only four REPEAT blocks may nest.");
                } else {
                    argument = source(tokens.take("condition"), loops);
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
                encodeInstruction(name, tokens, loops, out);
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

export function assemble(sourceText) {
    return assembleLines(sourceText.split(/\r?\n/));
}

export function assembleWithMap(sourceText) {
    const lines = sourceText.split(/\r?\n/);
    const ends = new Uint32Array(lines.length);
    const bytes = assembleLines(lines, ends);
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
    constructor(bytes, start = 0, end = bytes.length) {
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
        return new Reader(this.bytes, start, this.pos);
    }
}

function showSource(value, reader, loops) {
    if (value < 15) return `r${value}`;
    if (value >= 16 && value <= 31) return `b${value - 16}`;
    if (value >= 32 && value <= 47) return `z${value - 32}`;
    if (value === 48 && loops) return "i";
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
        if ((value & 64) && !loops) reader.fail("Indexed SLICE outside REPEAT.");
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

export function disassemble(bytes) {
    if (!(bytes instanceof Uint8Array)) throw new TypeError("Expected a Uint8Array.");
    if (bytes.length > MAX_PROGRAM) invalid("Program exceeds the physical witness limit.");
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

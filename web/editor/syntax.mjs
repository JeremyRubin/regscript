export class AssemblyError extends Error {
    constructor(line, detail) {
        super(`Line ${line}: ${detail}`);
        this.name = "AssemblyError";
        this.line = line;
    }
}

const blocks = new Set(["MAIN", "ROUTINE", "REPEAT", "UNROLL!", "IF", "ELSE", "BATCH", "CODEBLOCK!", "DEADCODE!"]);
const sections = new Set(["MAIN", "ROUTINE"]);
export const directives = ["CODEBLOCK!", "DEADCODE!", "DATA!", "UNROLL!", "RAW!", "ASSERT!"];
export const memoryDeclarations = ["EMPTY", "FILL"];

// Consume quoted punctuation before looking for comments or statement ends.
// Keep match.index in the original source even when a literal changes size.
const lexemes = /#[^\r\n]*|\r\n|[\r\n]|(?:ascii\([ \t]*"((?:[^"\\\r\n]|\\["\\])*)"[ \t]*\)|u64([lb])e\([ \t]*(\d{1,20}|0x[\da-f]{1,16})[ \t]*\))(?=[\s,#;{}]|$)|[^\s,#;{}]+|[,;{}]/gi;

function byteLiteral(match, op, line) {
    if (!["CONST", "VERIFY_EQUAL", "DATA!", "RAW!", "CALL", "LOADCURVE"].includes(op))
        throw new AssemblyError(line, "Typed literals require a byte string operand.");
    const [, text, order, number] = match;
    if (text !== undefined) {
        if (/[^\x20-\x7e]/.test(text))
            throw new AssemblyError(line, "Use printable ASCII and escape only quotes and backslashes.");
        const value = text.replace(/\\(["\\])/g, "$1");
        return "0x" + value.replace(/./g, c => c.charCodeAt(0).toString(16));
    }
    if (number !== undefined) {
        const word = BigInt(number);
        if (word < 2n ** 64n) {
            const hex = word.toString(16).padStart(16, "0");
            return "0x" + (order.toLowerCase() === "l" ? hex.match(/../g).reverse().join("") : hex);
        }
    }
    throw new AssemblyError(line, 'Use ascii("text"), u64le(n) or u64be(n) with an unsigned 64-bit integer.');
}

// Keep compound operands together while allowing whitespace around punctuation.
function operands(text) {
    return text.trim().replace(/\b(push|pop)\s*\(\s*(m\d+)\s*\)/gi, "$1($2)").replace(/\s*([+-]=?|[:|=])\s*/g, "$1")
        .replace(/\s*\[\s*/g, "[").replace(/\s*\.\.\s*/g, "..").replace(/\s*\]/g, "]").split(/[\s,]+/).filter(Boolean);
}

function unrollRange(args, line) {
    const [reg, keyword, range, by, stride = "1"] = args;
    const [lo, hi, ...rest] = (range ?? "").split("..");
    const number = /^(?:\d{1,20}|0x[\da-f]{1,17})$/i;
    if (!/^(?:_|r(?:[0-9]|1[0-4]))$/i.test(reg) || keyword?.toUpperCase() !== "IN" ||
        !(args.length === 3 || (args.length === 5 && by.toUpperCase() === "STEP")) ||
        rest.length || ![lo, hi, stride].every(n => number.test(n)))
        throw new AssemblyError(line, "Use UNROLL! r0 IN 0..12 STEP 3 { ... }. Use _ to omit the load. STEP is optional.");
    const first = BigInt(lo), end = BigInt(hi), step = BigInt(stride);
    if (first >= end || end > 2n ** 64n || !step || step >= 2n ** 64n)
        throw new AssemblyError(line, "UNROLL! needs an increasing word range and a positive 64-bit step.");
    return {reg, first, step, count:Number(1n + (end - first - 1n) / step)};
}

export function sliceWidth(mode, length) {
    return mode.toLowerCase().startsWith("bytes") ? Number(length) : Math.max(1, Math.ceil(Number(length) / 8));
}

export function parseAssembly(text) {
    const records = [], assertions = [], stack = [];
    let words = [], line = 1, start = 1, from = 0, closed = "";
    let banks = 0, cursors = 0, routines = 0, main = false, budget = false, raw = false;
    function fail(detail, at = start) { throw new AssemblyError(at, detail); }
    for (const match of text.matchAll(lexemes)) {
        const token = match[0];
        if (token.startsWith("#")) continue;
        if (/^[\r\n]/.test(token)) { line++; continue; }
        if (token === "}") {
            if (words.length) fail("Expected ';' or '{' before '}'.");
            const open = stack.pop();
            if (!open) fail("Unexpected '}'.", line);
            closed = open.op;
            if (closed === "CODEBLOCK!" || closed === "DEADCODE!") {
                if (open.first === records.length) fail(`A ${closed} must contain statements.`, open.line);
                const first = records[open.first];
                (first.codeBlocks ??= []).push({name:open.name, end:records.length, line:open.line});
                if (closed === "CODEBLOCK!") continue;
            }
            if (closed === "UNROLL!") records.push({op:"}", args:[], line, copies:open.unroll.count - 1});
            else if (!sections.has(closed)) records.push({op: "}", args: [], line});
            continue;
        }
        if (token !== ";" && token !== "{") {
            if (!words.length) { start = line; from = match.index; }
            words.push(/^(?:ascii|u64[lb]e)\(/i.test(token) ? byteLiteral(match, words[0]?.toUpperCase(), line) : token);
            continue;
        }
        const statement = words.join(" ");
        words = [];
        const head = /^(\w+!?)(.*)$/.exec(statement);
        if (!head) fail("Expected a statement.", statement ? start : line);
        const op = head[1].toUpperCase();
        if (directives.includes(op + "!")) fail(`Use ${op}! for this assembler directive.`);
        if (op.endsWith("!") && !directives.includes(op)) fail(`Unknown assembler directive ${op}.`);
        const declaration = memoryDeclarations.includes(op) && /\s+CURSORS\s*\(([^()]*)\)$/i.exec(head[2]);
        const body = declaration ? head[2].slice(0, declaration.index) : head[2];
        let args = operands(body);
        if (args.includes("_", op === "UNROLL!" ? 1 : 0) || statement.includes("‹"))
            fail(`Fill the unfinished operand in ${op}.`);
        // Keep checks out of the statement stream. They have no byte range,
        // including inside a code block or a copy generated by UNROLL!.
        if (op === "ASSERT!") {
            if (stack.at(-1)?.op === "BATCH") fail("ASSERT! requires a deque leaf outside BATCH.");
            const check = /^\s+(@[a-z]\w*|PROGRAM)\.(start|end|length|pages)\s*(==|!=|<=|>=|<|>)\s*(\d+|0x[\da-f]+)\s*$/i.exec(body);
            if (token !== ";" || !check || !Number.isSafeInteger(Number(check[4])))
                fail("Use ASSERT! @name.length == 5; or ASSERT! PROGRAM.length <= 131072;");
            const [, name, property, comparison, value] = check;
            const field = property.toLowerCase();
            const label = name.startsWith("@") ? name : null;
            if (!label && field !== "length" && field !== "pages") fail("Use PROGRAM.length or PROGRAM.pages.");
            assertions.push({label, field, comparison, expected:Number(value), line:start});
            continue;
        }
        if (op === "FILL") {
            const initializer = /^\s*\(\s*(0|z"")\s*\)\s+(.+)$/i.exec(body);
            if (!initializer) fail('Use FILL(0) for fixed-width cells or FILL(z"") for variable-width cells.');
            args = [initializer[1].toLowerCase(), ...operands(initializer[2])];
        }
        const alias = op === "ROUTINE" && token === ";";
        let signature;
        if (op === "ROUTINE") {
            const decl = /^\s+(f\d+)\s*\(([^()]*)\)\s+RETURNS\s*\(([^()]*)\)\s*(?:=\s*(f\d+))?$/i.exec(body);
            if (!decl || decl[1].toLowerCase() !== "f" + routines)
                fail(`Expected ROUTINE f${routines}() RETURNS () { ... }.`);
            const target = decl[4]?.toLowerCase();
            if (alias !== Boolean(target) || (alias && target !== "f" + (routines - 1)))
                fail("A routine alias must name the immediately preceding routine.");
            const list = value => value.trim() ? value.split(",").map(r => r.trim().toLowerCase()) : [];
            const inputs = list(decl[2]);
            if (inputs.length > 15 || inputs.some((r, i) => r !== "r" + i))
                fail("Parameters must be consecutive registers starting at r0, up to r14.");
            let returns = 0;
            for (const r of list(decl[3])) {
                const bit = /^r(?:[0-9]|1[0-4])$/.test(r) ? 1 << Number(r.slice(1)) : 0;
                if (bit <= returns) fail("List return registers r0 through r14 in strictly increasing order.");
                returns |= bit;
            }
            signature = {arity: inputs.length, returns};
            args = target ? [decl[1], target] : [decl[1]];
        }
        if (!alias && blocks.has(op) !== (token === "{")) fail(`Expected '${blocks.has(op) ? "{" : ";"}' after ${op}.`);
        if ((op === "CODEBLOCK!" || op === "DEADCODE!" || op === "DATA!" ||
             (op === "CONST" && args[2]?.toUpperCase() === "AS")) && stack.some(frame => frame.unroll))
            fail("Define labels outside UNROLL! so each label names a unique byte range.");
        if (op === "CODEBLOCK!" || op === "DEADCODE!") {
            if (!stack.length || stack.at(-1).op === "BATCH" || args.length !== 1)
                fail(`Use ${op} @name { ... } around statements in a routine or MAIN.`);
            // The DEADCODE! prefix belongs to the source statement, outside its label.
            if (op === "DEADCODE!") records.push({op, args:[], name:args[0], line:start, from, to:match.index + 1});
            stack.push({op, name:args[0], line:start, first:records.length});
            closed = "";
            continue;
        }
        if (op === "SLICE") {
            const [mode, dst, src, start, length, pad, width] = args;
            const program = src?.toUpperCase() === "PROGRAM";
            const span = program && args.length === 4 && start.startsWith("@");
            if (program && pad) fail("PROGRAM slices do not support PAD.");
            if (!span && (![5, 7].includes(args.length) || (pad && pad.toUpperCase() !== "PAD")))
                fail("Use SLICE unit dst src start length [PAD resultBytes];");
            args = span ? [dst, mode.toLowerCase(), src, start] :
                [dst, mode.toLowerCase(), src, start, length, width ?? String(sliceWidth(mode, length))];
        }
        if (op === "REPEAT") {
            const range = /^\s*\(\s*0\s*\.\.=\s*(0x[\da-f]+|\d+)\s*\)\s*$/i.exec(body);
            if (!range) fail("Use an inclusive range such as REPEAT(0..=1) { ... }.");
            args = [range[1]];
        }
        if (op === "BATCH" && body.trim()) fail("Use BATCH { CALL ... CLOBBER; ... }.");
        if (stack.at(-1)?.op === "BATCH" && op !== "CALL") fail("Only CALL is allowed in BATCH.");
        if (op === "ELSE") {
            if (closed !== "IF" || args.length) fail("Expected ELSE { immediately after an IF block.");
            records.pop(); // ELSE separates the two arms of one encoded IF.
        }
        if (sections.has(op) || memoryDeclarations.includes(op) || op === "BUDGET") {
            if (stack.length || main || raw) fail(`Unexpected ${op} declaration.`);
            if (memoryDeclarations.includes(op)) {
                if (banks === 64) fail("Declare at most 64 memory regions.");
                if (routines) fail("Declare all memory before routines.");
                const dimensions = op === "FILL" ? args.slice(1) : args;
                if (dimensions.length !== 2 || !new RegExp(`^m${banks}\\[\\d+\\]$`, "i").test(dimensions[1])) {
                    const form = op === "FILL" ? `FILL(${args[0]})` : "EMPTY";
                    fail(`Expected ${form} type m${banks}[count];`);
                }
                banks++;
            } else if (op === "ROUTINE") {
                if (routines === 255) fail("At most 255 routines can be declared.");
                routines++;
            } else if (op === "MAIN") {
                if (args.length) fail("Use MAIN { ... }.");
                main = true;
            } else {
                if (budget || banks || routines) fail("Declare BUDGET once, before memory and routines.");
                budget = true;
            }
        } else if (!stack.length) {
            if (op !== "RAW!" || records.length) fail("Expected a declaration or MAIN { ... }.");
            raw = true;
        }
        closed = "";
        const record = {op, args, line: start, from, to: match.index + 1};
        if (op === "UNROLL!") {
            record.unroll = unrollRange(args, start);
            record.args = [];
        }
        if (op === "DATA!") {
            if (args.length !== 2 || !args[0].startsWith("@"))
                fail("Use DATA! @name 0x...; in a routine or MAIN.");
            // Both instructions map to the directive. Use the normal IF depth,
            // body length and CONST payload label rules.
            records.push({...record, op:"IF", args:['z""']},
                         {...record, op:"CONST", args:["r0", args[1], "AS", args[0]]},
                         {...record, op:"}", args:[]});
            continue;
        }
        if (signature) record.signature = signature;
        if (declaration) {
            const ids = declaration[1].split(",");
            for (const id of ids) {
                if (cursors === 255) fail("Declare at most 255 cursors.");
                if (id.trim().toLowerCase() !== "c" + cursors) fail("Expected cursor c" + cursors + ".");
                cursors++;
            }
            record.cursorCount = ids.length;
        }
        records.push(record);
        if (token === "{") stack.push(record);
    }
    if (words.length) fail("Expected ';' or '{' after the statement.");
    if (stack.length) fail(`Missing '}' for ${stack.at(-1).op}.`, stack.at(-1).line);
    if (!main && !raw) fail("A deque leaf requires MAIN { ... }.", line);
    return {records, assertions};
}

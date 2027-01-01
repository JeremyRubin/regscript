// Use the editor's physical source map so payloads, loop bodies and batch
// records are never mistaken for independent opcodes.
import {readFileSync} from "node:fs";
import {assembleWithMap, disassemble} from "../../web/editor/assembly.mjs";

function sites([hex, edits]) {
    const raw = Buffer.from(hex, "hex");
    const source = disassemble(Uint8Array.from(raw), 0xda, {foldUnrolls: false});
    const {bytes, sourceAt} = assembleWithMap(source);
    if (!raw.equals(bytes)) throw Error("program failed byte-exact reassembly");
    const lines = source.split("\n");
    const replacements = new Map();
    const result = [];
    for (let start = 0; start < raw.length;) {
        const statement = sourceAt(start);
        if (statement.op === "RAW!") throw Error("opaque instruction");
        let end = start + 1;
        while (end < raw.length && sourceAt(end) === statement) ++end;
        if (edits?.[start]) {
            // Let the assembler relocate labels and recompute container sizes
            // with valid instructions of the same size. Proposed opcodes are
            // structural SUCCESS in the current ISA and must never execute.
            const {line, op} = statement;
            if (!lines[line - 1].trim().startsWith(op + " ")) throw Error("expected standalone instruction");
            const next = Buffer.from(edits[start], "hex");
            if (![3, 4].includes(next.length)) throw Error("invalid replacement length");
            lines[line - 1] = next.length === 3 ? "MOVE r0 r0;" : "ADD r0 r0 r0;";
            replacements.set(line, next);
        }
        result.push([statement.op, start, end]);
        start = end;
    }
    if (!edits) return result;
    if (replacements.size !== Object.keys(edits).length) throw Error("unmapped edit");
    if (!replacements.size) return hex;
    const layout = assembleWithMap(lines.join("\n"));
    for (let offset = 0; offset < layout.bytes.length && replacements.size; ++offset) {
        const line = layout.sourceLineAt(offset);
        const next = replacements.get(line);
        if (!next) continue;
        const expected = next.length === 3 ? "MOVE" : "ADD";
        if (layout.sourceAt(offset).op !== expected) throw Error("invalid replacement");
        layout.bytes.set(next, offset);
        replacements.delete(line);
    }
    if (replacements.size) throw Error("missing placeholder");
    return Buffer.from(layout.bytes).toString("hex");
}

console.log(JSON.stringify(JSON.parse(readFileSync(0, "utf8")).map(sites)));

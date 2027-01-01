// Use the editor's physical source map so payloads, loop bodies and batch
// records are never mistaken for independent opcodes.
import {readFileSync} from "node:fs";
import {assembleWithMap, disassemble} from "../../web/editor/assembly.mjs";

function sites(hex) {
    const raw = Buffer.from(hex, "hex");
    const source = disassemble(Uint8Array.from(raw), 0xda, {foldUnrolls: false});
    const {bytes, sourceAt} = assembleWithMap(source);
    if (!raw.equals(bytes)) throw Error("program failed byte-exact reassembly");
    const result = [];
    for (let start = 0; start < raw.length;) {
        const statement = sourceAt(start);
        if (statement.op === "RAW!") throw Error("opaque instruction");
        let end = start + 1;
        while (end < raw.length && sourceAt(end) === statement) ++end;
        result.push([statement.op, start, end]);
        start = end;
    }
    return result;
}

console.log(JSON.stringify(JSON.parse(readFileSync(0, "utf8")).map(sites)));

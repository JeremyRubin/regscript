import {readFileSync} from "node:fs";
import {join} from "node:path";
import {assemble, assembleWithMap, disassemble} from "../editor/assembly.mjs";
import {parseAssembly} from "../editor/syntax.mjs";

const read = id => JSON.parse(readFileSync(join(process.argv[2], id + ".json"), "utf8"));
const scripts = {};
for (const {id, kind} of read("examples")) {
    if (kind === "scan" || kind === "transaction") continue;
    const fixture = read(id);
    const version = fixture.leafVersion ?? (parseInt(fixture.context.controlHex.slice(0, 2), 16) & 0xfe);
    const assembly = fixture.assembly ?? disassemble(Buffer.from(fixture.programHex, "hex"), version);
    const hex = fixture.programHex ?? Buffer.from(assemble(assembly, version)).toString("hex");
    const statements = parseAssembly(assembly, version === 0xda);
    // The canonical disassembly puts each instruction on its own line.
    const positioned = statements.filter(s => s.op === "SIGHASH" && s.args[1].endsWith("|CODEPOSITION"));
    if (positioned.length) {
        const {bytes, sourceLineAt} = assembleWithMap(assembly, version);
        for (const s of positioned) {
            const pc = bytes.findIndex((_, i) => sourceLineAt(i) === s.line);
            if (pc < 0 || bytes[pc] >> 4 !== 13) throw new Error("Missing SIGHASH offset");
            s.args.push(pc);
        }
    }
    scripts[id] = {hex, statements: statements.map(({op, args}) => ({op, args}))};
}
process.stdout.write(JSON.stringify(scripts));

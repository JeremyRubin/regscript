import {readFileSync} from "node:fs";
import {join} from "node:path";
import {assemble, assembleWithMap, disassemble} from "../editor/assembly.mjs";
import {parseAssembly} from "../editor/syntax.mjs";

const read = id => JSON.parse(readFileSync(join(process.argv[2], id + ".json"), "utf8"));
const scripts = {};
for (const {id, kind, regscriptOnly} of read("examples")) {
    if (kind === "scan" || kind === "transaction") continue;
    const fixture = read(id);
    const version = fixture.leafVersion ?? (parseInt(fixture.context.controlHex.slice(0, 2), 16) & 0xfe);
    const hex = fixture.programHex ?? Buffer.from(assemble(fixture.assembly, version)).toString("hex");
    if (regscriptOnly) {
        scripts[id] = {hex};
        continue;
    }
    // Each expanded SIGHASH needs its own physical CODEPOSITION.
    const assembly = fixture.assembly && !/\bUNROLL!/i.test(fixture.assembly) ? fixture.assembly :
        disassemble(Buffer.from(hex, "hex"), version, {foldUnrolls:false});
    const {records:statements} = parseAssembly(assembly, version === 0xda);
    const positioned = statements.filter(s => s.op === "SIGHASH" && s.args[1].toUpperCase().endsWith("|CODEPOSITION"));
    if (positioned.length) {
        const {bytes, sourceAt} = assembleWithMap(assembly, version);
        let pc = 0;
        for (const s of positioned) {
            while (pc < bytes.length && sourceAt(pc).from !== s.from) pc++;
            if (pc === bytes.length || bytes[pc] >> 4 !== 13) throw new Error("Missing SIGHASH offset");
            s.args.push(pc);
        }
    }
    scripts[id] = {hex, statements: statements.map(({op, args}) => ({op, args}))};
}
process.stdout.write(JSON.stringify(scripts));

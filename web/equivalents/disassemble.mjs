import {readFileSync} from "node:fs";
import {join} from "node:path";
import {assemble, disassemble} from "../editor/assembly.mjs";
import {parseAssembly} from "../editor/syntax.mjs";

const read = id => JSON.parse(readFileSync(join(process.argv[2], id + ".json"), "utf8"));
const scripts = {};
for (const {id, kind} of read("examples")) {
    if (kind === "scan" || kind === "transaction") continue;
    const fixture = read(id);
    const version = fixture.leafVersion ?? (parseInt(fixture.context.controlHex.slice(0, 2), 16) & 0xfe);
    const assembly = fixture.assembly ?? disassemble(Buffer.from(fixture.programHex, "hex"), version);
    const hex = fixture.programHex ?? Buffer.from(assemble(assembly, version)).toString("hex");
    scripts[id] = {hex, statements: parseAssembly(assembly, version === 0xda).map(({op, args}) => ({op, args}))};
}
process.stdout.write(JSON.stringify(scripts));

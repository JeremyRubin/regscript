import {readFileSync} from "node:fs";
import {join} from "node:path";
import {assemble, disassemble} from "../editor/assembly.mjs";

const read = id => JSON.parse(readFileSync(join(process.argv[2], id + ".json"), "utf8"));
const scripts = {};
for (const {id, kind} of read("examples")) {
    if (kind === "scan" || kind === "transaction") continue;
    const fixture = read(id);
    const assembly = fixture.assembly ?? disassemble(Buffer.from(fixture.programHex, "hex"),
        parseInt(fixture.context.controlHex.slice(0, 2), 16) & 0xfe);
    scripts[id] = {assembly, size: fixture.programHex === undefined ? assemble(assembly, fixture.leafVersion).length : fixture.programHex.length / 2};
}
process.stdout.write(JSON.stringify(scripts));

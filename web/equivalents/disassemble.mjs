import {readFileSync} from "node:fs";
import {join} from "node:path";
import {disassemble} from "../editor/assembly.mjs";

const read = id => JSON.parse(readFileSync(join(process.argv[2], id + ".json"), "utf8"));
const scripts = {};
for (const {id, kind} of read("examples")) {
    if (kind === "scan" || kind === "transaction") continue;
    const fixture = read(id);
    scripts[id] = fixture.assembly ?? disassemble(Buffer.from(fixture.programHex, "hex"),
        parseInt(fixture.context.controlHex.slice(0, 2), 16) & 0xfe);
}
process.stdout.write(JSON.stringify(scripts));

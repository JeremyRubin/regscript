#!/usr/bin/env node
// Offline authoring command. Assembly and schedule checks never trigger a layout search.
import {execFile} from "node:child_process";
import {readFileSync, writeFileSync} from "node:fs";
import {pipeline} from "node:stream/promises";
import {fileURLToPath} from "node:url";
import {parseArgs, promisify} from "node:util";
import {assemble, assembleWithMap, disassemble} from "../web/editor/assembly.mjs";

const usage = `Usage
  node demo/schedule.mjs check INPUT [--explain]
  node demo/schedule.mjs suggest INPUT [--explain]
  node demo/schedule.mjs repack INPUT NEW_SOURCE --using group|split
  node demo/schedule.mjs encode INPUT NEW_ITEM --using min6|local

INPUT and NEW_SOURCE are RegScript assembly. NEW_ITEM is a binary witness item.
Set PYTHON to a Python 3.14 executable if needed.`;

async function run() {
    const {positionals, values} = parseArgs({allowPositionals: true, options: {
        explain: {type: "boolean"}, using: {type: "string"}, help: {type: "boolean"}
    }});
    if (values.help) return console.log(usage);
    const [command, input, output] = positionals;
    const methods = {repack: ["group", "split"], encode: ["min6", "local"]};
    const write = Object.hasOwn(methods, command);
    if (write ? positionals.length !== 3 || !methods[command].includes(values.using) :
        !["check", "suggest"].includes(command) || positionals.length !== 2 || values.using !== undefined)
        throw new Error(usage);

    const {bytes, sourceAt} = assembleWithMap(readFileSync(input, "utf8"));
    const backend = fileURLToPath(new URL("./schedule_report.py", import.meta.url));
    const args = ["-B", backend, values.using ?? command];
    if (values.explain) args.push("--explain");
    // Large programs can exceed the pipe buffer. Drain the response while
    // streaming the input, and close stdin as soon as the last byte is sent.
    const job = promisify(execFile)(process.env.PYTHON ?? "python3.14", args, {maxBuffer: 12 * 1024 * 1024});
    const [{stdout}] = await Promise.all([job, pipeline([bytes], job.child.stdin)]);
    const report = JSON.parse(stdout);
    console.log(`${report.answer.toUpperCase()} (${report.scope}) — ${report.reason}`);
    const item = report.encoded === null ? "unavailable" : `${report.encoded} bytes`;
    console.log(`Decoded ${bytes.length} bytes, stock item ${item}`);
    if (report.arrival !== null)
        console.log(`At arrival ${report.arrival}, 64 earlier pages may still be live.`);
    if (report.pages) {
        const at = offset => {
            const op = sourceAt(offset);
            if (!op) return `byte ${offset}`;
            const label = op.op === "}" && bytes[offset] === 255 ? "BATCH terminator" : op.op;
            return `${label} line ${op.line} (byte ${offset})`;
        };
        console.log("Possible execution reads and last Zstd match destinations");
        for (const {page, execution_until, read, match_until} of report.pages) {
            const reasons = [];
            if (execution_until !== null) {
                let why = read ? at(read.offset) : "conservative scan";
                if (read?.slice_at != null) why += ` read by ${at(read.slice_at)}`;
                if (read?.call_at != null) why += ` via ${at(read.call_at)}`;
                reasons.push(`${why} through page ${execution_until}`);
            }
            if (match_until !== null) reasons.push(`Zstd copies into page ${match_until}`);
            console.log(`  page ${page} — ${reasons.join(", ")}`);
        }
        for (const {start, length, page, shifts} of report.hints ?? []) {
            const delta = shifts.map(n => n > 0 ? `+${n}` : String(n)).join(" or ");
            console.log(`  Layout hint only — the ${length}-byte routine starting at ${at(start)}` +
                ` spans pages ${page} and ${page + 1}. Try shifting by ${delta} bytes and recheck.`);
        }
    }
    if (command === "check") return;
    for (const {method, change, size} of report.choices) {
        const effect = methods.encode.includes(method) ? "same leaf" : "new leaf";
        console.log(`  ${method} — ${change} (${effect}, YES, ${size} bytes)`);
    }
    if (report.choices.length)
        console.log("Check policy, signatures, funding and relay before use. Only scheduling was checked.");
    else console.log("No checked alternative found in this search.");
    if (!write) return;
    if (!report.output) throw new Error("Requested alternative unavailable. No file written.");
    const candidate = Buffer.from(report.output, "hex");
    let data = candidate;
    if (command === "repack") {
        data = disassemble(candidate) + "\n";
        if (!candidate.equals(assemble(data))) throw new Error("Reassembly changed the candidate bytes");
    }
    writeFileSync(output, data, {flag: "wx"});
    console.log(`Wrote ${output}`);
    if (command === "repack")
        console.log("Repacking drops comments and ASSERT! checks. Reapply any layout checks to the new source.");
}

try {
    await run();
} catch (error) {
    if (!(error instanceof Error)) throw error;
    console.error(error.message);
    process.exitCode = 1;
}

import {createRunner} from "./wasm/runtime.mjs";

const form = document.getElementById("hashlock-demo");
const digest = form.elements.namedItem("digest");
const stream = form.elements.namedItem("stream");
const output = document.getElementById("demo-result");
const matching = "00".repeat(32);
const witnesses = {matching, changed: "01" + matching.slice(2), trailing: matching + "00"};
let runner;
let revision = 0;

function display(state, message) {
  output.dataset.state = state;
  output.textContent = message;
}

function bytes(hex) {
  const result = new Uint8Array(hex.length / 2);
  for (let i = 0; i < result.length; ++i)
    result[i] = Number.parseInt(hex.slice(2 * i, 2 * i + 2), 16);
  return result;
}

function describe(result, expected, streamLength) {
  if (result.state === "accepted")
    return `Accepted. READ consumed all 32 bytes. The SHA-256 prefix ${result.registers[0]} matched the commitment. Execution spent ${result.spent} work units.`;
  if (result.phase === "execute" && result.offset === 0)
    return `Rejected at READ. The stream contains ${streamLength} of the 32 bytes required. Execution spent ${result.spent} work units before READ.`;
  if (result.phase === "execute" && result.offset === 6)
    return `Rejected at VERIFY_EQUAL. The SHA-256 prefix was ${result.registers[0]} and the commitment was ${expected}. Execution spent ${result.spent} work units before VERIFY_EQUAL.`;
  if (result.phase === "exit")
    return `Rejected at exit. The prefix matched, but READ consumed only ${result.streamOffset} of ${streamLength} bytes. Execution spent ${result.spent} work units.`;
  return `Rejected. ${result.reason}`;
}

async function run() {
  const current = ++revision;
  const expected = digest.value.trim().toLowerCase();
  const hex = stream.value.trim();
  if (!/^[0-9a-f]{8}$/.test(expected)) {
    display("invalid", "Enter exactly eight hexadecimal digits for the four-byte commitment.");
    return;
  }
  if (hex.length % 2 || /[^0-9a-f]/i.test(hex)) {
    display("invalid", "Enter the witness stream as pairs of hexadecimal digits.");
    return;
  }
  display("pending", "Running the RegScript interpreter…");
  runner ??= createRunner().catch(error => {
    runner = undefined;
    throw error;
  });
  try {
    const vm = await runner;
    if (current !== revision) return;
    // Wire template from RegScript.VM.hashlock, specialized to READ 32 / HASH 4.
    const program = Uint8Array.of(0, 32, 0x10, 4, 1, 0, 0xc0, 0xff, 4, ...bytes(expected));
    const witness = bytes(hex);
    const result = vm.debug({program, stream: witness, leafVersion: 0xe8}, "end");
    display(result.state, describe(result, expected, witness.length));
  } catch (error) {
    if (current === revision)
      display("error", `The interpreter could not run. ${error.message}`);
  }
}

form.addEventListener("input", () => {
  ++revision;
  display("pending", "Inputs changed. Run the interpreter to check this witness.");
});
form.addEventListener("submit", event => {
  event.preventDefault();
  run();
});
for (const button of form.querySelectorAll("[data-witness]")) {
  button.addEventListener("click", () => {
    digest.value = "66687aad";
    stream.value = witnesses[button.dataset.witness];
    run();
  });
}
run();

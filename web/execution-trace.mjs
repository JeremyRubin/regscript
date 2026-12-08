const stepButton = document.querySelector("#trace-step");
const caption = document.querySelector("#trace-caption");
const state = document.querySelector("#trace-state");
const cursor = document.querySelector("#trace-cursor");
const bytes = [...document.querySelectorAll(".trace-bytes li")];
const instructions = [...document.querySelectorAll(".trace-program li")];
const registers = [...document.querySelectorAll(".trace-registers dd code")];
const descriptions = [
  caption.textContent,
  "READ moves the seven witness bytes into r0 and advances the cursor.",
  "HASH writes the 32-byte SHA-256 digest of r0 into r1.",
  "VERIFY_EQUAL matched the digest. The witness stream is exhausted and the program accepts.",
];

let runner, input, step = 0;

async function loadTrace() {
  const [response, {assemble}, {createRunner}] = await Promise.all([
    fetch(new URL("./wasm/hashlock.json", import.meta.url)),
    import("./editor/assembly.mjs"),
    import("./wasm/runtime.mjs"),
  ]);
  if (!response.ok) throw new Error(`Hashlock download failed (HTTP ${response.status}).`);
  const {assembly, streamHex} = await response.json();
  const stream = Uint8Array.from(streamHex.match(/../g), pair => Number.parseInt(pair, 16));
  input = {program: assemble(assembly), stream};
  runner = await createRunner();
}

function showPoint(point) {
  step = point.step;
  const accepted = point.state === "accepted";
  state.textContent = accepted ? "Accepted" : `${step} / ${instructions.length} steps`;
  state.classList.toggle("accepted", accepted);
  cursor.textContent = `${point.streamOffset} / ${input.stream.length} bytes read`;
  bytes.forEach((byte, i) => byte.classList.toggle("consumed", i < point.streamOffset));
  instructions.forEach((instruction, i) => {
    instruction.classList.toggle("executed", i < step);
    if (i === step) instruction.setAttribute("aria-current", "step");
    else instruction.removeAttribute("aria-current");
  });
  registers.forEach((register, i) => {
    const value = point.registers[i];
    register.textContent = value || "empty";
    register.title = value;
  });
  caption.textContent = descriptions[step];
  stepButton.firstElementChild.textContent = accepted ? "Reset" : "Step";
  stepButton.lastElementChild.textContent = accepted ? "↺" : "→";
}

stepButton.addEventListener("click", async () => {
  if (stepButton.hasAttribute("aria-busy")) return;
  stepButton.setAttribute("aria-busy", "true");
  try {
    if (!runner) await loadTrace();
    const point = runner.debug(input, step === instructions.length ? 0 : step + 1);
    if (point.state !== "paused" && point.state !== "accepted") throw new Error(point.reason);
    showPoint(point);
  } catch {
    caption.textContent = "The trace could not run. Try again or open the example in the playground.";
  } finally {
    stepButton.removeAttribute("aria-busy");
  }
});
stepButton.hidden = false;

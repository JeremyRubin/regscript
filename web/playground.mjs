import {assembleWithMap, disassemble} from "./editor/assembly.mjs";
import {attachCompletion} from "./editor/completion.mjs";
import {createDebugger} from "./debugger.mjs";

const el = id => document.getElementById(id);
const source = el("source"), stream = el("stream"), context = el("context"), example = el("example");
const runButton = el("run"), info = el("diagnostic");
const contextHelp = el("context-help"), useLocal = el("use-local");
const presets = new Map();
const scriptPanel = el("script-panel"), delegationPanel = el("delegation-panel");
const pretty = new Intl.NumberFormat("en-US");
const statIds = ["spent", "remaining", "dispatches", "hashes", "blocks", "witness"];
const drafts = new Map();
let selected = "", fixture = null, loading = 0, worker = null, pendingEdit = null;
let program = null, witness = null, sourceLineAt = null;
let debugLine = null;
const completion = attachCompletion(source, el("complete"), el("completion"), () => exampleVersion(fixture));
const inspector = createDebugger(showDebugLine);
const hex = bytes => Array.from(bytes, n => n.toString(16).padStart(2, "0")).join("");

function parseStream(input) {
  const text = input.replace(/\s/g, "");
  if (text.length > 8_000_000) throw new Error("Stream exceeds the physical witness limit.");
  if (text.length % 2 || /[^0-9a-f]/i.test(text)) throw new Error("Enter complete pairs of hexadecimal digits.");
  const bytes = new Uint8Array(text.length / 2);
  for (let i = 0; i < bytes.length; i++) bytes[i] = parseInt(text.slice(i * 2, i * 2 + 2), 16);
  return bytes;
}

function editorMark() {
  const text = source.value;
  const highlight = el("highlight");
  const lines = text.split("\n");
  const escaped = s => s.replace(/[&<>]/g, x => ({"&":"&amp;", "<":"&lt;", ">":"&gt;"}[x]));
  if (text.length < 80_000 && lines.length <= 2000) {
    highlight.innerHTML = escaped(text).replace(/#[^\n]*|\b0x[\da-f]*\b|\b(?:r\d+|stack|i)\b|\b[A-Z][A-Z\d_|]*\b/gi, token => {
      const style = token.startsWith("#") ? "comment" : /^0x/i.test(token) ? "literal" :
        /^(?:r\d+|stack|i)$/i.test(token) ? "reg" : /^[A-Z][A-Z\d_|]*$/.test(token) ? "op" : "";
      return style ? `<span class="tok-${style}">${token}</span>` : token;
    }) + "\n";
  } else highlight.textContent = text + "\n";
  el("gutter").textContent = lines.length <= 5000 ? lines.map((_, index) => index + 1).join("\n") : "";
  syncScroll(); cursor();
}

function syncScroll() {
  el("highlight").scrollTop = source.scrollTop; el("highlight").scrollLeft = source.scrollLeft;
  el("gutter").scrollTop = source.scrollTop;
  if (debugLine !== null) positionLine(false);
}

function positionLine(reveal) {
  if (debugLine === null || el("assembly-pane").hidden) return;
  const style = getComputedStyle(source);
  const height = parseFloat(style.lineHeight);
  const top = parseFloat(style.paddingTop) + (debugLine - 1) * height;
  if (reveal && (top < source.scrollTop || top + height > source.scrollTop + source.clientHeight)) {
    source.scrollTop = Math.max(0, top - source.clientHeight / 3);
  }
  const marker = el("debug-line");
  marker.style.height = height + "px";
  marker.style.top = (top - source.scrollTop) + "px";
}

function showDebugLine(line) {
  debugLine = line;
  const marker = el("debug-line");
  marker.hidden = line === null;
  if (line === null) delete marker.dataset.line;
  else { marker.dataset.line = line; positionLine(true); }
}

function cursor() {
  if (el("assembly-pane").hidden) { el("cursor").textContent = "Hexadecimal"; return; }
  const before = source.value.slice(0, source.selectionStart);
  el("cursor").textContent = `Ln ${before.split("\n").length}, Col ${before.length - before.lastIndexOf("\n")}`;
}

function resultView(state, title, message, outcome) {
  document.querySelector(".result-card").dataset.state = state;
  el("result-title").textContent = title;
  el("result-note").textContent = message;
  const values = outcome?.ok
    ? [outcome.spent, outcome.remaining, outcome.dispatches, outcome.hashCalls, outcome.hashBlocks, outcome.witnessBytes]
    : [null, null, null, null, null, outcome?.witnessBytes];
  values.forEach((n, i) => el(statIds[i]).textContent = n == null ? "—" : pretty.format(n) + (i === 5 ? " B" : ""));
  const meter = document.querySelector(".work-meter");
  const fraction = outcome?.ok ? outcome.spent / (outcome.spent + outcome.remaining) : 0;
  meter.firstElementChild.style.width = Math.min(100, fraction * 100) + "%";
  meter.setAttribute("aria-label", outcome?.ok ? `${Math.round(fraction * 100)}% of work budget used` : "Work use unavailable");
}

function cancel() {
  if (worker) { worker.terminate(); worker = null; }
  runButton.innerHTML = '<span aria-hidden="true">▷</span>Run script';
}

function validate() {
  clearTimeout(pendingEdit);
  let error = "";
  try { ({bytes:program, sourceLineAt} = assembleWithMap(source.value, exampleVersion(fixture))); }
  catch (e) { program = sourceLineAt = null; error = e.message; }
  const programHex = program ? hex(program) : null;
  el("program-size").textContent = program ? `${pretty.format(program.length)} B bytecode` : "Assembly error";
  el("bytecode").value = programHex?.match(/.{1,64}/g)?.join("\n") || "";
  updateContext(programHex);
  info.textContent = error; info.hidden = !error;
  source.setAttribute("aria-invalid", String(Boolean(error)));
  let streamError = "";
  try { witness = parseStream(stream.value); }
  catch (e) { witness = null; streamError = e.message; }
  el("stream-error").textContent = streamError;
  stream.setAttribute("aria-invalid", String(Boolean(streamError)));
  el("stream-size").textContent = witness ? `${pretty.format(witness.length)} B` : "Invalid hex";
  el("debug-start").disabled = runButton.disabled = !program || !witness || !fixture;
  if (error || streamError) resultView("error", "Input error", error || streamError);
  return !runButton.disabled;
}

function updateContext(programHex) {
  let help = "";
  let commitmentChanged = false;
  if (fixture && context.value === "fixed") {
    commitmentChanged = programHex !== null && programHex !== fixture.programHex;
    help = commitmentChanged
      ? "Your edit changes the bytecode. The example’s spent output commits to the original bytecode, so verification will stop before the script runs."
      : "The example’s spent output commits to the original bytecode. You can edit the witness stream here, or use a local test transaction to try script changes.";
  } else if (fixture) {
    help = "The playground builds a one-input, one-output transaction whose spent output commits to your current bytecode.";
    if (fixture.context) help += " Example signatures and transaction checks may fail in this context.";
  }
  if (contextHelp.textContent !== help) contextHelp.textContent = help;
  useLocal.hidden = !commitmentChanged;
}

function edited({immediate = false} = {}) {
  clearTimeout(pendingEdit);
  inspector.close();
  cancel();
  resultView("ready", "Ready to run", "Run the edited program to update the result.");
  el("debug-start").disabled = runButton.disabled = true;
  if (immediate) validate();
  else pendingEdit = setTimeout(validate, 100);
}

function exampleVersion(data) {
  return data?.context ? parseInt(data.context.controlHex.slice(0, 2), 16) & 0xfe : data?.leafVersion ?? 0xda;
}

function runInput() {
  return {program, stream:witness, context:context.value === "fixed" ? fixture.context : undefined,
    leafVersion: exampleVersion(fixture)};
}

function run() {
  if (!fixture) return;
  inspector.close();
  completion.close();
  if (worker) {
    cancel(); resultView("ready", "Stopped", "Run the script to start again."); return;
  }
  if (!validate()) return;
  let current;
  try { current = new Worker(new URL("./play-worker.mjs", import.meta.url), {type:"module"}); }
  catch (e) { resultView("error", "Interpreter unavailable", e.message); return; }
  worker = current;
  runButton.textContent = "Stop";
  resultView("running", "Running…", "Executing the program in a local WebAssembly worker.");
  current.onmessage = ({data}) => {
    if (worker !== current) return;
    cancel();
    if (data.error) { resultView("error", "Interpreter error", data.error); return; }
    const r = data.result;
    if (!r.ok) {
      resultView("rejected", "Rejected", r.reason, r);
    } else if (r.successMarker) {
      resultView("reserved", "Reserved success", "The pre-execution scan found an upgrade marker. No instructions executed.", r);
    } else resultView("accepted", "Accepted", context.value === "fixed"
      ? "The program and witness verified against the example transaction."
      : "The program and witness verified against the local test transaction.", r);
  };
  current.onerror = event => {
    if (worker !== current) return;
    cancel(); resultView("error", "Interpreter error", event.message || "Could not load the worker.");
  };
  current.postMessage(runInput());
}

function editorView(bytes) {
  completion.close();
  el("complete").disabled = bytes || source.disabled;
  el("assembly-pane").hidden = bytes; el("byte-pane").hidden = !bytes;
  el("assembly-tab").setAttribute("aria-pressed", String(!bytes)); el("byte-tab").setAttribute("aria-pressed", String(bytes));
  cursor(); syncScroll();
  if (debugLine !== null && !bytes) positionLine(true);
}

function loadInputs(draft) {
  source.value = draft?.source ?? fixture.assembly;
  stream.value = draft?.stream ?? fixture.streamHex;
  context.value = draft?.context ?? (fixture.context ? "fixed" : "local");
  context.disabled = !fixture.context; context.options[0].disabled = !fixture.context;
  source.scrollTop = source.scrollLeft = 0; source.setSelectionRange(0, 0);
  editorMark(); editorView(false);
  resultView("ready", "Ready to run", "Run the script to verify the witness.");
  if (validate() && !draft) run();
}

async function loadExample(id) {
  if (fixture) {
    const modified = source.value !== fixture.assembly || stream.value !== fixture.streamHex ||
      context.value !== (fixture.context ? "fixed" : "local");
    if (modified) drafts.set(selected, {source:source.value, stream:stream.value, context:context.value});
    else drafts.delete(selected);
  }
  const request = ++loading;
  selected = id; fixture = null; example.value = id;
  updateContext(null);
  clearTimeout(pendingEdit); cancel(); inspector.close(); completion.close();
  el("debug-start").disabled = el("complete").disabled = runButton.disabled = source.disabled = stream.disabled = context.disabled = el("reset").disabled = true;
  info.hidden = true;
  const preset = presets.get(id);
  scriptPanel.hidden = false;
  delegationPanel.hidden = true;
  const comparisons = el("comparisons");
  comparisons.hidden = false;
  for (const details of comparisons.querySelectorAll("details")) details.open = false;
  const pending = `${preset.label} — translation and execution pending.`;
  el("simplicity-comparison").textContent = id === "hashlock"
    ? "Policy sketch for the original example: take a witness of type [u8; 7], hash its seven bytes with SHA-256, and assert that the result equals the committed digest. Execution pending."
    : pending;
  const gsr = {
    hashlock: "Stack script for the original example (hex literals denote pushes): OP_SIZE OP_7 OP_EQUALVERIFY OP_SHA256 <6b88c087247aa2f07ee1c5956b8e1a9f4c7f892a70e324f1bb3d161e05ca107b> OP_EQUAL. Execution pending.",
    "shrincs-stateful": "The historical GSR BXMSS-8 verifier uses macros and OP_TX. Its 336-byte program spends in 1,447 WU. The prototype uses an earlier grind rule. Playground execution pending.",
    "shrincs-stateless": "The historical GSR fallback uses a 514-byte program and a 5,777-byte signature. The transaction weighs 6,742 WU. Playground execution pending.",
  };
  el("gsr-comparison").textContent = gsr[id] ?? pending;
  el("example-description").textContent = preset.description;
  const draftLink = el("example-draft");
  draftLink.href = `guide/text/${preset.doc}.html`;
  draftLink.textContent = preset.kind === "local" ? "Assembly reference" :
    preset.doc.startsWith("web/") ? "Read the guide" : "Read the draft";
  draftLink.hidden = false;
  resultView("loading", "Loading…", "Reading the example.");
  try {
    const data = await loadJSON(`${id}.json`);
    if (preset.kind !== "local") {
      if (preset.kind === "transaction") {
        const {showDelegation} = await import("./delegation.mjs");
        if (request !== loading) return;
        await showDelegation(delegationPanel, data);
        if (request !== loading) return;
        scriptPanel.hidden = true;
        delegationPanel.hidden = false;
        return;
      }
      const bytes = parseStream(data.programHex);
      let assembly;
      try { assembly = data.assembly ?? disassemble(bytes, exampleVersion(data)); }
      catch (error) {
        if (preset.kind !== "scan") throw error;
        assembly = `RAW 0x${data.programHex}`;
      }
      data.assembly = `# ${preset.label}\n${assembly}`;
    }
    if (request !== loading) return;
    fixture = data;
    source.disabled = stream.disabled = el("reset").disabled = false;
    loadInputs(drafts.get(id));
  } catch (e) {
    if (request === loading) resultView("error", "Example unavailable", e.message);
  }
}

source.addEventListener("input", () => { editorMark(); edited(); });
stream.addEventListener("input", () => edited());
context.addEventListener("change", () => edited({immediate: true}));
useLocal.onclick = () => {
  context.value = "local";
  edited({immediate: true});
  context.focus();
};
source.addEventListener("scroll", syncScroll);
for (const event of ["keyup", "click", "select"]) source.addEventListener(event, cursor);
document.addEventListener("keydown", event => {
  if ((event.ctrlKey || event.metaKey) && event.key === "Enter") { event.preventDefault(); run(); }
});
el("assembly-tab").onclick = () => editorView(false);
el("byte-tab").onclick = () => { if (fixture) validate(); editorView(true); };
el("reset").onclick = () => { cancel(); inspector.close(); drafts.delete(selected); loadInputs(null); };
el("debug-start").onclick = () => {
  if (inspector.isOpen()) { inspector.close(); return; }
  if (!fixture || !validate()) return;
  if (worker) {
    cancel(); resultView("ready", "Ready to run", "Run the script to verify the witness.");
  }
  editorView(false);
  inspector.open(runInput(), source.value, sourceLineAt);
};
runButton.onclick = run;
el("copy").onclick = async () => {
  const field = el("byte-pane").hidden ? source : el("bytecode");
  const label = el("copy");
  try {
    await navigator.clipboard.writeText(field.value);
    label.textContent = "Copied";
  } catch {
    field.focus(); field.select(); label.textContent = "Selection ready";
  }
  setTimeout(() => { label.textContent = "Copy"; }, 1300);
};
el("save").onclick = () => {
  if (!fixture) return;
  const assembly = el("byte-pane").hidden;
  const value = assembly ? source.value : el("bytecode").value;
  const url = URL.createObjectURL(new Blob([value], {type:"text/plain"}));
  const link = document.createElement("a");
  link.href = url; link.download = selected + (assembly ? ".asm" : ".hex"); link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
};
example.onchange = () => {
  const url = new URL(location.href); url.searchParams.set("example", example.value);
  history.replaceState(null, "", url); loadExample(example.value);
};
async function loadJSON(name) {
  const response = await fetch(new URL(`./wasm/${name}`, import.meta.url));
  if (!response.ok) throw new Error(`Example download failed (HTTP ${response.status}).`);
  return response.json();
}

async function loadCatalog() {
  try {
    const choices = await loadJSON("examples.json");
    const groups = new Map();
    for (const item of choices) {
      presets.set(item.id, item);
      if (!groups.has(item.group)) {
        const group = document.createElement("optgroup");
        group.label = item.group;
        groups.set(item.group, group);
      }
      groups.get(item.group).append(new Option(item.label, item.id));
    }
    example.replaceChildren(...groups.values());
    example.disabled = false;
    const wanted = new URL(location.href).searchParams.get("example");
    await loadExample(presets.has(wanted) ? wanted : "fips");
  } catch (error) {
    resultView("error", "Could not load examples", error.message);
  }
}

loadCatalog();

new ResizeObserver(() => { if (debugLine !== null) positionLine(true); }).observe(source);

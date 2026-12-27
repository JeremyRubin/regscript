import {assembleWithMap, disassemble, PAGE_BYTES} from "./editor/assembly.mjs";
import {attachCodeBuffer} from "./editor/code-buffer.mjs";
import {attachCompletion} from "./editor/completion.mjs";
import {createDebugger} from "./debugger.mjs";
import {attachScheduling} from "./scheduling.mjs";
import {SCRIPT_LANGUAGES, witnessPlacements} from "./witness-sizes.mjs";

const el = id => document.getElementById(id);
const source = el("source"), stream = el("stream"), context = el("context"), example = el("example");
const runButton = el("run"), info = el("diagnostic");
const embeddedPreview = el("embedded-preview");
const contextHelp = el("context-help"), useLocal = el("use-local");
const presets = new Map();
const scriptPanel = el("script-panel"), delegationPanel = el("delegation-panel");
const pretty = new Intl.NumberFormat("en-US");
const statIds = ["spent", "remaining", "dispatches", "hashes", "blocks", "witness"];
const drafts = new Map();
let selected = "", fixture = null, loading = 0, worker = null, pendingEdit = null;
let program = null, witness = null, sourceAt = null;
let embedded = [];
let debugLine = null;
const completion = attachCompletion(source, el("complete"), el("completion"), () => exampleVersion(fixture));
const inspector = createDebugger(showDebugLine);
const scheduling = attachScheduling(id => {
  example.value = id;
  example.onchange();
}, switchPreview);
const hex = bytes => Array.from(bytes, n => n.toString(16).padStart(2, "0")).join("");
const wrapHex = text => text.match(/.{1,64}/g)?.join("\n") ?? "";

function parseStream(input) {
  const text = input.replace(/\s/g, "");
  if (text.length > 8_000_000) throw new Error("Stream exceeds the physical witness limit.");
  if (text.length % 2 || /[^0-9a-f]/i.test(text)) throw new Error("Enter complete pairs of hexadecimal digits.");
  const bytes = new Uint8Array(text.length / 2);
  for (let i = 0; i < bytes.length; i++) bytes[i] = parseInt(text.slice(i * 2, i * 2 + 2), 16);
  return bytes;
}

function positionLine(reveal) {
  if (debugLine === null || el("assembly-pane").hidden) return;
  const style = getComputedStyle(source);
  const height = parseFloat(style.lineHeight);
  const top = parseFloat(style.paddingTop) + (debugLine - 1) * height;
  if (reveal) {
    const margin = 2 * height;
    if (top < source.scrollTop) source.scrollTop = Math.max(0, top - margin);
    else if (top + height > source.scrollTop + source.clientHeight)
      source.scrollTop = top + height + margin - source.clientHeight;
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
  runButton.innerHTML = '<span aria-hidden="true">▷</span>' + (activeView === "preview" ? "Run preview" : "Run script");
}

function showEmbedded() {
  embeddedPreview.hidden = !embedded.length || (activeView !== "assembly" && activeView !== "byte");
  if (embeddedPreview.hidden || !embeddedPreview.open) {
    el("embedded-code").textContent = "";
    return;
  }
  el("embedded-code").textContent = embedded.map(({name, start, end, asCode}) => {
    const data = `DATA! ${name} 0x${hex(program.subarray(start, end))};`;
    const code = asCode();
    return code ? `# ${data}\n${code}` : `${data}\n# Opaque bytes. No matching instruction sequence in this context.`;
  }).join("\n\n");
}
embeddedPreview.addEventListener("toggle", showEmbedded);

function validate() {
  clearTimeout(pendingEdit);
  let error = "";
  embedded = [];
  // Scan examples include intentionally malformed programs. Replay their
  // original bytes directly. Any edited source uses the spending assembler.
  if (fixture?.expectedState && fixture.expectedState !== "accepted" && source.value === fixture.assembly) {
    program = parseStream(fixture.programHex);
    sourceAt = () => null;
  } else try { ({bytes:program, sourceAt, embedded} = assembleWithMap(source.value, exampleVersion(fixture))); }
  catch (e) { program = sourceAt = null; error = e.message; }
  showEmbedded();
  if (program && fixture && exampleVersion(fixture) === 0xda && presets.get(selected).kind !== "scan")
    scheduling.update(program, sourceAt, selected, fixture, source.value === fixture.assembly);
  else scheduling.clear();
  const programHex = program ? hex(program) : null;
  showSize();
  el("bytecode").value = wrapHex(programHex ?? "");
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
      ? "The example transaction commits to the original program. Use a local transaction for edits."
      : "Uses the original program and transaction. Witness bytes can be edited.";
  } else if (fixture) {
    help = "Runs your program in a new transaction with one input and one output.";
    if (fixture.context) help += " Signatures tied to the example transaction may fail.";
  }
  if (contextHelp.textContent !== help) contextHelp.textContent = help;
  useLocal.hidden = !commitmentChanged;
}

function edited({immediate = false} = {}) {
  clearTimeout(pendingEdit);
  inspector.close();
  cancel();
  resultView("ready", "Ready to run", activeView === "preview" ? "Run the preview with the edited witness." : "Run the edited program to update the result.");
  el("debug-start").disabled = runButton.disabled = true;
  if (immediate) validate();
  else pendingEdit = setTimeout(validate, 100);
}

function exampleVersion(data) {
  return data?.context ? parseInt(data.context.controlHex.slice(0, 2), 16) & 0xfe : data?.leafVersion ?? 0xda;
}

function runInput() {
  // A preview always tests decoded bytes locally. The binary download
  // includes the transport selector and cannot be executed as bytecode.
  if (activeView === "preview")
    return {program:scheduling.trial.program ?? program, stream:witness, leafVersion:exampleVersion(fixture)};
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
  resultView("running", "Running…", "The browser is checking the spend.");
  current.onmessage = ({data}) => {
    if (worker !== current) return;
    cancel();
    if (data.error) { resultView("error", "Interpreter error", data.error); return; }
    const r = data.result;
    if (!r.ok) {
      resultView("rejected", "Rejected", r.reason, r);
    } else if (r.successMarker) {
      resultView("reserved", "Accepted by a SUCCESS marker", "The scan found a reserved marker that accepts the spend before the program runs.", r);
    } else if (activeView === "preview") resultView("accepted", "Accepted", scheduling.trial.source
      ? "The rewritten program passed with this witness in a local transaction."
      : "The unchanged decoded program passed locally. Witness size here uses the uncompressed program.", r);
    else resultView("accepted", "Accepted", context.value === "fixed"
      ? "The program and witness verified against the example transaction."
      : "The program and witness verified against the local test transaction.", r);
  };
  current.onerror = event => {
    if (worker !== current) return;
    cancel(); resultView("error", "Interpreter error", event.message || "Could not load the worker.");
  };
  current.postMessage(runInput());
}

const extensions = {assembly:"asm", byte:"hex", gsr:"gsr", simplicity:"simf"};
const views = [...Object.keys(extensions), "preview", "transaction"];
const buffers = Object.fromEntries(["assembly", "gsr", "simplicity"].map(name => [
  name, attachCodeBuffer(el(name + "-pane"), name, text => { el("cursor").textContent = text; }),
]));
const previewBuffer = attachCodeBuffer(el("preview-assembly"), "assembly", text => {
  if (activeView === "preview") el("cursor").textContent = text;
});
const listings = new Map();
const comparisonEdits = new Map();
let activeView = "assembly";

function showSize() {
  const item = activeView === "preview" && scheduling.trial.item;
  el("program-size").textContent = item ? `${pretty.format(item.length)} B encoded item` :
    program ? `${pretty.format(program.length)} B bytecode` : "Assembly error";
}

function pageSource(page) {
  // An unrolled body can map back to an earlier line within the page.
  let first, to = 0;
  for (let offset = page * PAGE_BYTES; offset < (page + 1) * PAGE_BYTES; ++offset) {
    const statement = sourceAt(offset);
    if (!statement) continue;
    if (!first || statement.from < first.from) first = statement;
    to = Math.max(to, statement.to);
  }
  return first && {line:first.line, from:first.from, to};
}

function previewFormat(showHex) {
  const field = el("preview-hex");
  el("preview-assembly").hidden = showHex;
  field.hidden = !showHex;
  el("preview-toggle").textContent = showHex ? "Show assembly" : "Show hex";
  if (showHex) {
    if (!field.value) {
      field.value = wrapHex(hex(scheduling.trial.item));
      field.scrollTop = 0;
    }
    el("cursor").textContent = "ZSTD-P2 · hexadecimal";
  } else {
    previewBuffer.draw();
    previewBuffer.cursor();
  }
}
el("preview-toggle").onclick = () => previewFormat(el("preview-hex").hidden);

function switchPreview(selectedPreview, reveal = false) {
  const trial = scheduling.trial;
  const first = trial && el("preview-tab").hidden;
  el("preview-tab").hidden = !trial;
  el("assembly-tab").textContent = trial ? "Original" : "RegScript";
  el("byte-tab").textContent = trial ? "Original bytecode" : "Bytecode";
  if (!trial) {
    previewBuffer.load("");
    el("preview-hex").value = "";
  } else if (first) {
    el("preview-tab").textContent = trial.source ? "Preview · ASM" : "Preview · Zstd";
    el("preview-encoding").hidden = !trial.item;
    previewFormat(false);
    el("preview-title").textContent = trial.info.title + " · Read only";
    el("preview-note").textContent = trial.info.text;
  }
  // A search can finish after the user has opened a translation.
  if (isComparison(activeView) || activeView === "transaction") return;
  editorView(selectedPreview ? "preview" : "assembly");
  if (reveal) {
    el("script-editor").scrollIntoView();
    visibleField().focus({preventScroll:true});
  }
}

function isComparison(view) {
  return view === "gsr" || view === "simplicity";
}

function comparisonKey(view) {
  return selected + "." + extensions[view];
}

function openSource(view, text, initial) {
  const buffer = buffers[view];
  const start = view === "gsr" ? "\n# Spending condition\n" : "\nfn main()";
  const entry = initial ? text.indexOf(start) + 1 : 0;
  buffer.field.disabled = false;
  buffer.load(text, entry);
}

async function showComparison(view) {
  const key = comparisonKey(view);
  const field = buffers[view].field;
  const status = el("comparison-status");
  const ready = view === "gsr" ? "GSR assembly · source only" : "SimplicityHL · source only";
  if (field.dataset.listing === key) {
    status.textContent = ready;
    buffers[view].draw();
    buffers[view].cursor();
    return;
  }
  field.disabled = true;
  delete field.dataset.listing;
  buffers[view].load("");
  status.textContent = "Loading source…";
  el("copy").disabled = el("save").disabled = el("reset").disabled = true;
  try {
    if (!listings.has(key)) {
      const request = fetch(new URL("./equivalents/" + key, import.meta.url)).then(response => {
        if (!response.ok) throw new Error("HTTP " + response.status);
        return response.text();
      }).catch(error => { listings.delete(key); throw error; });
      listings.set(key, request);
    }
    const original = await listings.get(key);
    if (activeView !== view || key !== comparisonKey(view) || field.dataset.listing === key) return;
    field.dataset.listing = key;
    openSource(view, comparisonEdits.get(key) ?? original, !comparisonEdits.has(key));
    status.textContent = ready;
    el("copy").disabled = el("save").disabled = el("reset").disabled = false;
  } catch (error) {
    if (activeView === view && key === comparisonKey(view))
      status.textContent = "Source unavailable (" + error.message + "). Select this view to retry.";
  }
}

function editorView(view) {
  const preview = view === "preview";
  const switching = preview !== (activeView === "preview");
  activeView = view;
  if (switching) {
    cancel();
    inspector.close();
    el("execution-label").textContent = preview ? "Preview · local execution" : "Execution result";
    const message = !preview ? "Run the original script to update the result." : scheduling.trial.source
      ? "Run the rewritten program with your current witness in a local transaction. Your draft stays intact."
      : "The decoder reproduced the original bytes. Run preview tests that decoded program in a local transaction.";
    resultView("ready", "Ready to run", message);
  }
  showEmbedded();
  completion.close();
  const comparison = isComparison(view);
  const transaction = view === "transaction";
  scriptPanel.dataset.mode = comparison ? "comparison" : transaction ? "transaction" : "script";
  scriptPanel.classList.toggle("previewing", preview);
  if (!comparison && !transaction) scheduling.selectPreview(preview);
  for (const name of views) {
    const pane = name === "transaction" ? delegationPanel : el(name + "-pane");
    pane.hidden = name !== view;
    el(name + "-tab").setAttribute("aria-pressed", String(name === view));
  }
  el("complete").hidden = comparison || transaction || preview;
  el("complete").disabled = view !== "assembly" || source.disabled;
  el("file-actions").hidden = transaction;
  el("debug-start").hidden = preview;
  el("save").textContent = preview ? (scheduling.trial.source ? "Save .asm" : "Save binary") : "Save";
  el("reset").textContent = preview ? "Back to original" : comparison ? "Reset translation" : "Reset example";
  el("reset").disabled = el("save").disabled = el("copy").disabled = comparison
    ? buffers[view].field.dataset.listing !== comparisonKey(view) : !fixture;
  el("comparison-status").hidden = el("comparison-article").hidden = !comparison;
  showSize();
  if (comparison) {
    el("comparison-article").href = "posts/regscript-vs-" + view + ".html";
    if (selected) showComparison(view);
  } else if (preview) {
    const trial = scheduling.trial;
    const field = previewBuffer.field;
    if (!field.value) {
      // Measure and scroll only after the pane becomes visible.
      const span = trial.change ?? (trial.releasedPage == null ? null : pageSource(trial.releasedPage));
      previewBuffer.load(trial.source ?? source.value, span?.from);
      if (span) {
        el("preview-note").textContent += trial.source ? ` First change on line ${span.line}.` :
          ` See the source for page ${trial.releasedPage} starting on line ${span.line}.`;
        field.setSelectionRange(span.from, span.to);
        field.scrollTop = (span.line - 1) * parseFloat(getComputedStyle(field).lineHeight) - field.clientHeight / 2;
      }
    }
    previewFormat(!el("preview-hex").hidden);
  } else if (view === "assembly") {
    buffers.assembly.draw();
    buffers.assembly.cursor();
    if (debugLine !== null) positionLine(true);
  } else if (view === "byte") {
    el("cursor").textContent = "Hexadecimal";
  }
}

function loadInputs(draft) {
  buffers.assembly.load(draft?.source ?? fixture.assembly);
  stream.value = draft?.stream ?? fixture.streamHex;
  context.value = draft?.context ?? (fixture.context ? "fixed" : "local");
  context.disabled = !fixture.context; context.options[0].disabled = !fixture.context;
  editorView(activeView);
  resultView("ready", "Ready to run", "Run the script to verify the witness.");
  if (validate() && !draft && !isComparison(activeView)) run();
}

async function loadExample(id) {
  scheduling.clear();
  if (fixture) {
    const modified = source.value !== fixture.assembly || stream.value !== fixture.streamHex ||
      context.value !== (fixture.context ? "fixed" : "local");
    if (modified) drafts.set(selected, {source:source.value, stream:stream.value, context:context.value});
    else drafts.delete(selected);
  }
  const request = ++loading;
  selected = id; fixture = null; example.value = id;
  embedded = [];
  embeddedPreview.open = false;
  updateContext(null);
  clearTimeout(pendingEdit); cancel(); inspector.close(); completion.close();
  el("debug-start").disabled = el("complete").disabled = runButton.disabled = source.disabled = stream.disabled = context.disabled = el("reset").disabled = true;
  info.hidden = true;
  const preset = presets.get(id);
  const transaction = preset.kind === "transaction";
  const rows = el("encoding-rows");
  rows.replaceChildren();
  const names = [...SCRIPT_LANGUAGES];
  if (transaction) names[0] = "Delegation fixture";
  const placements = preset.regscriptOnly ? [] : witnessPlacements(preset.sizes);
  preset.sizes.forEach((size, index) => {
    if (!size) return;
    const {script, taggedProgram, framing, taggedFraming, witnessData, witness, taggedWitness} = size;
    const row = rows.insertRow();
    const label = document.createElement("th");
    label.scope = "row";
    label.textContent = names[index];
    row.append(label);
    const fields = {script, taggedProgram, framing, witnessData, witness, taggedWitness};
    const rawSizes = {taggedProgram: script, taggedWitness: witness};
    const {place, bytes} = placements[index] ?? {};
    for (const [field, n] of Object.entries(fields)) {
      const cell = row.insertCell();
      cell.textContent = n === undefined ? "—" : pretty.format(n);
      if (field === "framing" && taggedFraming !== undefined && n !== taggedFraming) {
        cell.append(" → ", pretty.format(taggedFraming));
      }
      if (place === 1 && n === bytes && (field === "witness" || field === "taggedWitness")) cell.classList.add("size-winner");
      const raw = rawSizes[field];
      if (n === undefined || raw === undefined) continue;
      if (n < raw) cell.classList.add("size-smaller");
      else if (n > raw) cell.classList.add("size-larger");
    }
  });
  const winner = placements.find(placement => placement?.place === 1);
  el("encoding-winner").textContent = "";
  if (winner) {
    const winnerNames = names.filter((_, index) => placements[index]?.place === 1);
    const result = winnerNames.length > 1 ? "Smallest witness (tie)" : "Smallest witness";
    el("encoding-winner").textContent = `${result} · ${winnerNames.join(" and ")}, ${pretty.format(winner.bytes)} B`;
  }
  el("encoding-scope").textContent = transaction ? "Totals for both input witnesses." :
    preset.group === "ZSTD-P2" ? "Compressed sizes appear only when the built-in program has a confirmed schedule." :
    preset.kind === "scan" ? "Size of the example witness, even if the scan rejects it." :
    preset.group === "Curve conformance" ? "RegScript conformance vector for loading explicit curve parameters." :
    "Sizes for the input that runs this program.";
  el("encoding-comparison-note").hidden = Boolean(preset.regscriptOnly);
  el("encoding-sizes").hidden = false;
  el("transaction-tab").hidden = !transaction;
  el("assembly-tab").hidden = el("byte-tab").hidden = transaction;
  el("gsr-tab").hidden = el("simplicity-tab").hidden = Boolean(preset.regscriptOnly);
  if (transaction) delegationPanel.textContent = "Loading transaction…";
  editorView(isComparison(activeView) && !preset.regscriptOnly ? activeView : transaction ? "transaction" : "assembly");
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
        showDelegation(delegationPanel, data);
        return;
      }
      const bytes = parseStream(data.programHex);
      let assembly;
      try { assembly = data.assembly ?? disassemble(bytes, exampleVersion(data)); }
      catch (error) {
        if (preset.kind !== "scan") throw error;
        assembly = `RAW! 0x${data.programHex};`;
      }
      data.assembly = `# ${preset.label}\n${assembly}`;
    }
    if (request !== loading) return;
    fixture = data;
    source.disabled = stream.disabled = el("reset").disabled = false;
    loadInputs(drafts.get(id));
  } catch (e) {
    if (request === loading) {
      resultView("error", "Example unavailable", e.message);
      if (transaction) delegationPanel.textContent = "Transaction unavailable: " + e.message;
    }
  }
}

source.addEventListener("input", () => { scheduling.clear(); edited(); });
for (const name of ["gsr", "simplicity"]) {
  const field = buffers[name].field;
  field.addEventListener("input", () => comparisonEdits.set(field.dataset.listing, field.value));
}
stream.addEventListener("input", () => edited());
context.addEventListener("change", () => edited({immediate: true}));
useLocal.onclick = () => {
  context.value = "local";
  edited({immediate: true});
  context.focus();
};
source.addEventListener("scroll", () => { if (debugLine !== null) positionLine(false); });
document.addEventListener("keydown", event => {
  if ((event.ctrlKey || event.metaKey) && event.key === "Enter" && scriptPanel.dataset.mode === "script") {
    event.preventDefault(); run();
  }
});
for (const view of views) {
  el(view + "-tab").onclick = () => {
    if (view === "byte" && fixture) validate();
    editorView(view);
  };
}
el("reset").onclick = async () => {
  if (activeView === "preview") return editorView("assembly");
  if (isComparison(activeView)) {
    const view = activeView, key = comparisonKey(view);
    const original = await listings.get(key);
    if (activeView === view && comparisonKey(view) === key) {
      comparisonEdits.delete(key);
      openSource(view, original, true);
    }
    return;
  }
  cancel(); inspector.close(); scheduling.clear(); drafts.delete(selected); loadInputs(null);
};
el("debug-start").onclick = () => {
  if (inspector.isOpen()) { inspector.close(); return; }
  if (!fixture || !validate()) return;
  if (worker) {
    cancel(); resultView("ready", "Ready to run", "Run the script to verify the witness.");
  }
  editorView("assembly");
  inspector.open(runInput(), source.value, sourceAt);
};
runButton.onclick = run;
function visibleField() {
  if (activeView === "preview") return el("preview-hex").hidden ? previewBuffer.field : el("preview-hex");
  return activeView === "byte" ? el("bytecode") : buffers[activeView].field;
}
el("copy").onclick = async () => {
  const field = visibleField();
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
  if (activeView === "preview") return scheduling.savePreview();
  const value = visibleField().value;
  const url = URL.createObjectURL(new Blob([value], {type:"text/plain"}));
  const link = document.createElement("a");
  link.href = url; link.download = selected + "." + extensions[activeView]; link.click();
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
    scheduling.examples(choices.filter(item => item.group === "ZSTD-P2"));
    example.disabled = false;
    const wanted = new URL(location.href).searchParams.get("example");
    await loadExample(presets.has(wanted) ? wanted : choices[0].id);
  } catch (error) {
    resultView("error", "Could not load examples", error.message);
  }
}

loadCatalog();

new ResizeObserver(() => { if (debugLine !== null) positionLine(true); }).observe(source);

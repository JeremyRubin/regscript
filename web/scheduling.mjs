import {PAGE_BYTES} from "./editor/assembly.mjs";
import {bufferBefore, dependencies, SLOTS} from "./editor/schedule.mjs";

const el = name => document.getElementById("schedule-" + name);
const ROW_HEIGHT = 5;
const bytes = n => n == null ? "—" : n.toLocaleString("en-US") + " B";
const verdict = {yes:"Yes", no:"No", uncertain:"Uncertain"};
const changes = {
  split:["Splitting the batch changes the program", "Separate calls let the caller finish without going back to read a batch terminator."],
  group:["Moving routines changes the program", "The preview groups routines by their last call and updates the call sites."],
  min6:["Same assembly, different Zstd matches", "Setting minMatch to 6 avoids the short copy here. The 16 KiB match window and 64-slot limit stay fixed."],
  local:["Same assembly, different compression", "Zstd now copies only within each page. It no longer needs to hold older pages for matches."],
};

function summary(info) {
  const {encoder, size, peak} = info;
  const label = size == null ? "Execution only" : `${encoder} Zstd · ${bytes(size)} encoded`;
  return `${peak} peak slots · ${label}`;
}

function previewText(original, trial) {
  const {info, method} = trial;
  const [title, change] = changes[method];
  const diff = info.size - original.size;
  const price = original.size == null ? "" : diff === 0 ? "Encoded size stays the same." :
    `The encoded program is ${bytes(Math.abs(diff))} ${diff < 0 ? "smaller" : "larger"}.`;
  const at = original.conflict;
  let effect = "";
  if (at != null) {
    const {slots, target} = bufferBefore(info.vm, info.matches, at);
    effect = `Page ${at} can now replace page ${slots[target]}.`;
  }
  return {title, text:[change, effect, price].filter(Boolean).join(" ")};
}

function drawLifetimes({vm, matches}) {
  const n = vm.length, chart = el("chart");
  chart.setAttribute("viewBox", `0 0 ${n} ${n}`);
  el("plot").style.height = n * ROW_HEIGHT + "px";
  const stride = Math.ceil((n - 1) / 4);
  const labels = el("labels"), axis = document.querySelector(".schedule-axis");
  labels.replaceChildren();
  axis.querySelectorAll("b").forEach(tick => tick.remove());
  function tick(parent, page, axis) {
    const b = document.createElement("b");
    b.textContent = page;
    b.style[axis] = (page + 0.5) * 100 / n + "%";
    parent.append(b);
  }
  // All SVG coordinates are page numbers from the checker.
  const shapes = [];
  for (let p = 0; p < n; p++) {
    if ((p % stride === 0 && p < n - stride / 2) || p === n - 1) {
      tick(axis, p, "left");
      shapes.push(`<path class="guide" d="M${p + .5} 0v${n}"/>`);
    }
    if ((p % 16 === 0 && p < n - 8) || p === n - 1) tick(labels, p, "top");
    const first = Math.min(vm[p], matches[p]), last = Math.max(vm[p], matches[p]);
    function bar(start, stop, kind) {
      if (start <= stop) shapes.push(`<rect x="${start}" y="${p}" width="${stop - start + 1}" height=".85" class="${kind}"/>`);
    }
    bar(p, p, "incoming");
    bar(p + 1, first, "both");
    bar(first + 1, last, vm[p] > matches[p] ? "execution" : "matches");
  }
  chart.innerHTML = shapes.join("") +
    `<rect id="schedule-row" width="${n}" height="1"/><path id="schedule-line" d="M.5 0v${n}"/>`;
}

export function attachScheduling(selectExample, switchEditor) {
  const panel = document.getElementById("scheduling");
  const arrival = el("arrival"), page = el("page"), button = el("try");
  let worker, program, sourceAt, original, trial, view;
  let buffer, timeline = false;
  let follow = location.hash === "#scheduling";

  function clear() {
    worker?.terminate();
    const hadPreview = Boolean(trial);
    worker = program = sourceAt = original = trial = view = null;
    if (hadPreview) switchEditor(false);
    panel.hidden = el("link").hidden = el("comparison").hidden = el("search").hidden = true;
    el("detail").hidden = el("action").hidden = el("export").hidden = true;
    button.disabled = false;
    timeline = false;
  }

  function examples(items) {
    for (const {id, label} of items) {
      const pick = document.createElement("button");
      pick.type = "button";
      pick.textContent = label;
      pick.value = id;
      pick.onclick = () => { follow = true; selectExample(id); };
      el("examples").append(pick);
    }
  }

  function report(answer, meta, title, explanation) {
    panel.dataset.answer = answer;
    const which = trial ? view === original ? "Original · " : "Preview · " : "";
    el("verdict").textContent = which + "GoodSchedule · " + (verdict[answer] ?? "Checking…");
    el("meta").textContent = meta;
    el("link").textContent = which + "Scheduling · " + (verdict[answer] ?? "Checking…") + " ↓";
    el("title").textContent = title;
    el("explanation").textContent = explanation;
    if (follow && answer) {
      follow = false;
      panel.open = true;
      requestAnimationFrame(() => panel.scrollIntoView());
    }
  }

  function update(bytesIn, lookup, selected, fixture, unchanged) {
    if (program && bytesIn.length === program.length && bytesIn.every((b, i) => b === program[i])) return;
    clear();
    program = bytesIn;
    sourceAt = lookup;
    panel.hidden = el("link").hidden = false;
    for (const pick of el("examples").querySelectorAll("button"))
      pick.setAttribute("aria-pressed", pick.value === selected);
    const n = Math.ceil(program.length / PAGE_BYTES);
    panel.open = n > SLOTS || follow;
    if (n <= SLOTS) {
      report("yes", `${bytes(program.length)} · Resident`, "The whole program fits",
        "Up to 128 KiB fits in 64 slots of 2 KiB each. No page needs eviction or a replacement tape. Choose a ZSTD-P2 example above to explore larger programs.");
      return;
    }
    const meta = `${n} pages · ${bytes(program.length)} decoded`;
    report("", meta, "Checking page lifetimes…", "");
    function unavailable(message) {
      report("uncertain", meta, "Analysis incomplete", message);
      worker?.terminate();
      worker = null;
    }
    let job;
    try { job = new Worker(new URL("./schedule-worker.mjs", import.meta.url), {type:"module"}); }
    catch (error) {
      if (!(error instanceof DOMException)) throw error;
      return unavailable(error.message);
    }
    worker = job;
    job.onerror = () => {
      if (worker !== job) return;
      if (original) searchResult("The layout search stopped. The original analysis still applies.");
      else unavailable("Could not start the scheduling worker.");
    };
    job.onmessage = ({data}) => {
      if (worker !== job) return;
      if (data.tryLayout) return searchResult(data.error);
      if (data.error) return unavailable(data.error);
      if ("trial" in data) return compare(data.trial);
      original = data.info;
      const {answer, conflict, size, vm, matches, peak} = original;
      original.title = answer === "yes" ? `At most ${peak} pages need to stay in memory` :
        answer === "no" ? `One slot short at page ${conflict}` : `Page ${conflict} might need an extra slot`;
      const fallback = answer === "yes" ? "Once execution and Zstd finish with a page, the next page can take its slot." :
        answer === "no" ? "All 64 older pages are still needed when this page arrives." :
        "The checker reserves slots for every possible path, including branches that may never run.";
      original.text = data.explain ?? fallback;
      if (answer === "no") original.text += " The example runs uncompressed.";
      if (size == null) original.text += " Only execution reads were checked.";
      const codeOnly = conflict != null && !dependencies(vm, matches, conflict).matches.length;
      button.textContent = codeOnly ? "Preview a code change" : "Preview an alternative";
      const action = codeOnly ? "Try splitting batches or regrouping routines to free a slot." :
        answer === "yes" ? "Look for fewer slots or fewer bytes by changing compression or calls." :
        "Look for a free slot by changing compression first, then rearranging calls if needed.";
      el("hint").textContent = action + " Open the result in a read-only tab alongside your draft.";
      el("action").hidden = false;
      show(original);
    };
    const sample = fixture.scheduling;
    job.postMessage({program, sample, original:sample && !unchanged ? fixture.assembly : undefined});
  }

  // Empty slots have no page number. An expired page is still in its
  // slot until a replacement actually overwrites it.
  const cells = Array.from({length:SLOTS}, () => {
    const cell = document.createElement("button");
    cell.type = "button";
    cell.tabIndex = -1; // The number field also selects every page.
    cell.onclick = () => { page.value = cell.value; inspect(); };
    el("cells").append(cell);
    return cell;
  });

  function drawBuffer(position, groups) {
    buffer = bufferBefore(view.vm, view.matches, position);
    const history = timeline || !buffer;
    el("slots").hidden = history;
    el("history").hidden = !history;
    el("toggle").hidden = !buffer;
    el("toggle").textContent = history ? "View memory slots" : "View page lifetimes";
    el("at").textContent = history ? "Page lifetimes" : `64 slots before page ${position} loads`;
    if (history) return;
    const needs = [];
    for (const [kind, pages] of Object.entries(groups))
      for (const p of pages) needs[p] = kind;
    for (const [index, p] of buffer.slots.entries()) {
      const cell = cells[index];
      cell.disabled = p === null;
      cell.textContent = p ?? "–";
      cell.value = p ?? "";
      cell.className = needs[p] ?? "reusable";
      cell.classList.toggle("target", index === buffer.target);
      const status = {execution:"execution", matches:"Zstd", both:"execution and Zstd"}[needs[p]];
      cell.title = p == null ? "Empty slot" : `Page ${p} · ${status ? "keep for " + status : "can be replaced"}`;
    }
  }

  function reason(p, position) {
    if (p > position) return `Page ${p} hasn’t loaded yet.`;
    if (p === position) return `Page ${p} is arriving. It needs one slot of its own.`;
    const read = view.vm[p] >= position, copy = view.matches[p] >= position;
    if (read || copy) {
      if (!read) return `Zstd copies bytes from page ${p} into page ${view.matches[p]}.`;
      if (copy) return "Execution and decompression share this slot. Count it only once.";
      return `The program ${view.answer === "no" ? "reads" : "may read"} page ${p} after loading page ${view.vm[p]}.`;
    }
    if (buffer && !buffer.slots.includes(p)) return `Page ${p} has already been replaced.`;
    return `Page ${p} can go. Its last use was at page ${Math.max(view.vm[p], view.matches[p])}.`;
  }

  function inspect(scroll = false) {
    const p = page.valueAsNumber;
    if (!view || !Number.isInteger(p) || p < 0 || p >= view.vm.length) return;
    el("reason").textContent = reason(p, arrival.valueAsNumber);
    for (const cell of cells) cell.classList.toggle("selected", cell.value === String(p));
    el("row").setAttribute("y", p);
    const container = el("plot").parentElement;
    const top = p * ROW_HEIGHT;
    if (scroll && (top < container.scrollTop || top + ROW_HEIGHT > container.scrollTop + container.clientHeight))
      container.scrollTop = top - container.clientHeight / 2;
    const first = p * PAGE_BYTES, last = Math.min(view.decoded, first + PAGE_BYTES) - 1;
    const until = end => end > p ? "through page " + end : "no later use";
    const lines = [
      `Bytes ${first.toLocaleString("en-US")}–${last.toLocaleString("en-US")}`,
      `Execution · ${until(view.vm[p])}`,
      `Zstd · ${view.size === null ? "unchecked" : until(view.matches[p])}`,
    ];
    const read = view.reads[p];
    if ((view === original || trial?.item) && read && view.vm[p] > p) {
      const at = read.sliceAt ?? read.offset;
      const src = sourceAt(at);
      if (src?.op) {
        const op = src.op === "}" && program[at] === 255 ? "Batch terminator" : src.op;
        lines.push(`${op} · line ${src.line} · byte ${at}`);
        const call = sourceAt(read.callAt);
        if (call) lines.push("Called from line " + call.line);
      }
    }
    el("read").textContent = lines.join("\n");
  }

  function count() {
    const position = arrival.valueAsNumber;
    const groups = dependencies(view.vm, view.matches, position);
    el("line").setAttribute("transform", `translate(${position} 0)`);
    el("position").textContent = position;
    el("prev").disabled = position === 0;
    el("next").disabled = position === view.vm.length - 1;
    const kept = groups.execution.length + groups.matches.length + groups.both.length;
    for (const [kind, pages] of Object.entries(groups)) {
      el(kind).textContent = pages.length;
      const pick = el(kind + "-pick");
      pick.disabled = !pages.length;
      pick.onclick = () => {
        page.value = pages.find(p => p > page.valueAsNumber) ?? pages[0];
        inspect(true);
      };
    }
    drawBuffer(position, groups);
    const uncertain = view.answer === "uncertain";
    el("count").textContent = `${kept} kept + 1 incoming = ${kept + 1} slots ${uncertain ? "possible" : "needed"}`;
    const old = buffer?.slots[buffer.target];
    el("outcome").dataset.state = !buffer || (kept >= SLOTS && uncertain) ? "possible" : kept >= SLOTS ? "full" : "fits";
    el("move").textContent = !buffer ? `The plan stopped at page ${view.conflict}. Only the page requirements are shown.` :
      kept >= SLOTS ? uncertain ? "All 64 earlier pages might still be needed." : `No slot is free for page ${position}.` :
      old == null ? `Page ${position} goes into an empty slot.` : `Page ${position} can replace page ${old}.`;
    inspect();
    return groups;
  }

  function show(info) {
    const switching = Boolean(view);
    view = info;
    el("before").setAttribute("aria-pressed", info === original);
    el("after").setAttribute("aria-pressed", info !== original);
    el("detail").hidden = false;
    const {encoder, size, decoded, conflict, at, fallback} = info;
    const preview = info !== original;
    report(info.answer, `${info.vm.length} pages · ${bytes(decoded)} decoded`, info.title, info.text);
    el("size").textContent = trial ? (preview ? "Preview" : "Original") + " · Same page selected in both views" : summary(info);
    el("export").hidden = !preview;
    el("tape").textContent = bytes(info.tapeBytes);
    const note = size == null ? "No compressed item was available." :
      size >= decoded ? "This encoding is too large. The compressed item must be smaller than the decoded program." : "";
    el("scope").textContent = [
      encoder === "Browser" ? "Edits use a local greedy encoder. Other Zstd matches can change the verdict." : "",
      fallback ? "The analysis hit its work limit and conservatively retained called routines." : "",
      note,
    ].filter(Boolean).join(" ");
    el("scope").hidden = !el("scope").textContent;
    drawLifetimes(info);
    arrival.max = page.max = info.vm.length - 1;
    if (!switching) arrival.value = conflict ?? Math.max(SLOTS, at);
    el("jump").textContent = conflict == null ? "Busiest page" : info.answer === "uncertain" ? "Possible conflict" : "First conflict";
    const groups = count();
    if (!switching) page.value = groups.matches.at(-1) ?? groups.execution.at(-1) ?? groups.both.at(-1) ?? 0;
    inspect(true);
  }

  function searchResult(message) {
    el("search").hidden = false;
    el("search").textContent = message;
  }

  function compare(result) {
    if (!result) {
      el("action").hidden = true;
      return searchResult("No improvement found in the layouts checked. Other layouts may still work. Your source is unchanged.");
    }
    trial = result;
    el("action").hidden = el("search").hidden = true;
    el("comparison").hidden = false;
    Object.assign(trial.info, previewText(original, trial));
    for (const [id, name, info] of [["before", "Original", original], ["after", "Preview", trial.info]]) {
      el(id).querySelector("strong").textContent = `${name} · ${verdict[info.answer]}`;
      el(id).querySelector("span").textContent = summary(info);
    }
    if (trial.source) {
      el("use").textContent = "Rewritten source for a new leaf";
      el("format").textContent = "Run the preview in the editor to test a local transaction. The rewrite loses comments and layout assertions. Review the policy and signatures before committing to this new program.";
      el("save").textContent = "Download source (.asm)";
    } else {
      const {info} = trial;
      // Focus a page whose Zstd lifetime ends earlier in the preview.
      const page = original.matches.findIndex((until, p) => original.conflict == null
        ? until > info.matches[p]
        : until >= original.conflict && info.matches[p] < original.conflict && info.vm[p] < original.conflict);
      if (page >= 0) trial.releasedPage = page;
      document.getElementById("preview-stats").textContent =
        `Encoded ${bytes(original.size)} → ${bytes(info.size)} · Peak slots ${original.peak} → ${info.peak}`;
      el("use").textContent = "Encoded program for the same leaf";
      el("format").textContent = "A witness builder can use this binary file as the program item. It includes the Zstd selector and replacement tape. Keep your assembly as it is and supply the other witness items separately.";
      el("save").textContent = "Download binary (.zstd-p2)";
    }
    switchEditor(true, true);
  }

  el("link").onclick = document.getElementById("preview-compare").onclick = () => { panel.open = true; };
  el("editor").onclick = () => switchEditor(true, true);
  el("toggle").onclick = () => { timeline = !timeline; count(); inspect(true); };
  el("prev").onclick = () => { arrival.stepDown(); count(); };
  el("next").onclick = () => { arrival.stepUp(); count(); };
  arrival.oninput = count;
  el("jump").onclick = () => { arrival.value = view.conflict ?? view.at; count(); };
  page.oninput = () => inspect(true);
  el("chart").onclick = e => {
    const rect = e.currentTarget.getBoundingClientRect();
    page.value = Math.min(view.vm.length - 1, Math.floor((e.clientY - rect.top) * view.vm.length / rect.height));
    inspect();
  };
  button.onclick = () => {
    button.disabled = true;
    searchResult("Checking the preview against the 64-slot limit…");
    worker.postMessage({tryLayout:true});
  };
  el("before").onclick = () => switchEditor(false);
  el("after").onclick = () => switchEditor(true);
  function savePreview() {
    const link = document.createElement("a");
    const blob = new Blob([trial.source ?? trial.item], {type:trial.source ? "text/plain" : "application/octet-stream"});
    link.href = URL.createObjectURL(blob);
    link.download = trial.source ? "alternative.asm" : "alternative.zstd-p2";
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  }
  el("save").onclick = savePreview;
  function selectPreview(selected) {
    if (!trial) return;
    const info = selected ? trial.info : original;
    if (info !== view) show(info);
  }
  return {update, clear, examples, get trial() { return trial; }, selectPreview, savePreview};
}

import {instructionHelp} from "./editor/completion.mjs";

const el = id => document.getElementById(id);
const fmt = new Intl.NumberFormat("en-US");

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function cellRow(label, hex, changed = false) {
  const row = element("div", undefined, changed ? "debug-cell changed" : "debug-cell");
  row.append(element("b", label));
  if (!hex) {
    row.append(element("span", "Empty"));
  } else if (hex.length <= 32) {
    row.append(element("code", hex), element("small", `${hex.length / 2} B`));
  } else {
    const details = element("details");
    details.append(element("summary", `${hex.slice(0, 16)}… · ${hex.length / 2} B`), element("code", hex));
    row.append(details);
  }
  return row;
}

function renderRegisters(registers, prior) {
  const rows = [];
  registers.forEach((hex, n) => {
    const changed = prior !== undefined && prior[n] !== hex;
    if (hex || changed) rows.push(cellRow("r" + n, hex, changed));
  });
  el("debug-registers").replaceChildren(...(rows.length ? rows : [element("p", "All 15 registers are empty.", "debug-empty")]));
}

function storageGroup(name, count, top, cursors) {
  const label = count > top.length ? `${name} · newest ${top.length} of ${count}` : `${name} · ${count}`;
  const rows = top.map((value, n) => cellRow(cursors ? `age ${n}` : (n ? `−${n}` : "Top"), value));
  const group = element("div");
  group.append(element("p", [label, ...(cursors ?? [])].join(" · "), "debug-stack"), ...rows);
  return group;
}

export function createDebugger(highlightLine) {
  const panel = el("debug-panel");
  const start = el("debug-start");
  const resultCard = document.querySelector(".result-card");
  const next = el("debug-next"), back = el("debug-prev"), play = el("debug-play"), finish = el("debug-finish");
  let worker = null, snapshot = null, source = "", statementAt, streamLength = 0;
  let focusAfterStep = null;
  let playing = false, playbackTimer = null, busy = false;

  function setPlayback(active) {
    clearTimeout(playbackTimer);
    playbackTimer = null;
    playing = active;
    play.textContent = active ? "Pause" : "Run 1/s";
    play.title = active ? "Pause automatic stepping" : "Advance one step per second";
  }

  function controls(isBusy) {
    busy = isBusy;
    next.disabled = finish.disabled = isBusy || snapshot?.state !== "paused";
    back.disabled = isBusy || !snapshot || snapshot.step === 0;
    play.disabled = !playing && (isBusy || snapshot?.state !== "paused");
    panel.setAttribute("aria-busy", String(isBusy));
  }

  function schedulePlayback() {
    // Wait for each replay to finish before scheduling another step.
    playbackTimer = setTimeout(() => {
      playbackTimer = null;
      if (playing && snapshot?.state === "paused") request(snapshot.step + 1, true);
    }, 1000);
  }

  function render(point) {
    const prior = point.state === "paused" || point.state === "accepted" ? snapshot : null;
    snapshot = point;
    panel.dataset.state = point.state;
    const statement = statementAt(point.offset);
    const line = statement?.line ?? null;
    const code = statement ? source.slice(statement.from, statement.to) : "";
    highlightLine(line);
    const titles = {paused:"Paused", accepted:"Accepted", reserved:"Accepted by a SUCCESS marker", rejected:"Rejected"};
    el("debug-status").textContent = titles[point.state];
    const opLabel = point.state === "paused" ? "Next" : point.state === "reserved" ? "Success marker" : "Stopped";
    const phaseText = point.phase === "exit" ? "Program exit" : "Witness and commitment checks";
    el("debug-location").textContent = line === null ? phaseText : `${opLabel} · line ${line} · byte ${point.offset}`;
    el("debug-instruction").textContent = code.length > 220 ? code.slice(0, 219) + "…" : code;
    el("debug-instruction").hidden = !code;
    const help = point.state === "reserved" ? "The scan found a reserved marker that accepts the spend before the program runs." :
      point.state === "accepted" ? "All checks passed and the program read the entire witness stream." :
      point.reason || instructionHelp(code);
    el("debug-help").textContent = help;
    const previousLine = statementAt(point.previousOffset)?.line ?? null;
    el("debug-last").textContent = previousLine === null ? "" : `Last completed · line ${previousLine}`;
    el("debug-state").hidden = !point.registers.length;
    if (point.registers.length) {
      el("debug-count").textContent = fmt.format(point.dispatches);
      el("debug-work").textContent = `${fmt.format(point.spent)} / ${fmt.format(point.spent + point.remaining)}`;
      el("debug-stream").textContent = `${fmt.format(point.streamOffset)} / ${fmt.format(streamLength)} B`;
      el("debug-loop-row").hidden = point.ordinal === null;
      el("debug-loop").textContent = point.ordinal;
      renderRegisters(point.registers, prior && point.step === prior.step + 1 ? prior.registers : undefined);
      el("debug-storage-title").textContent = point.deque ? "Memory" : "Stacks";
      const cursors = point.banks.map(() => []);
      point.cursors.forEach(({bank, age}, id) => cursors[bank].push(`c${id} at age ${age}`));
      const groups = point.deque
        ? point.banks.map(({count, newest}, id) => storageGroup(`m${id}`, count, newest, cursors[id]))
        : [storageGroup("Main", point.mainDepth, point.mainTop), storageGroup("Alternate", point.altDepth, point.altTop)];
      el("debug-storage").replaceChildren(...(groups.length ? groups : [element("p", "No memory declared.", "debug-empty")]));
    }
    const playbackHadFocus = document.activeElement === play;
    if (point.state !== "paused") setPlayback(false);
    controls(false);
    if (playbackHadFocus && play.disabled) el("debug-close").focus({preventScroll: true});
    // Disabling the active step control during replay can move focus to the body.
    if (focusAfterStep && [document.body, start, focusAfterStep].includes(document.activeElement)) {
      const button = !focusAfterStep.disabled ? focusAfterStep : !next.disabled ? next :
        !back.disabled ? back : el("debug-close");
      button.focus({preventScroll: focusAfterStep !== next || point.step !== 0});
    }
    focusAfterStep = null;
    if (playing) schedulePlayback();
  }

  function close() {
    setPlayback(false);
    worker?.terminate();
    worker = snapshot = statementAt = focusAfterStep = null;
    source = "";
    panel.hidden = true;
    resultCard.hidden = false;
    start.setAttribute("aria-expanded", "false");
    start.textContent = "Debug script";
    highlightLine(null);
  }

  function fail(message) {
    setPlayback(false);
    worker?.terminate();
    worker = snapshot = null;
    el("debug-status").textContent = "Debugger unavailable";
    panel.dataset.state = "error";
    el("debug-help").textContent = message;
    el("debug-instruction").hidden = el("debug-state").hidden = true;
    el("debug-location").textContent = el("debug-last").textContent = "";
    highlightLine(null);
    controls(false);
  }

  function open(input, text, sourceAt) {
    close();
    source = text;
    statementAt = sourceAt;
    streamLength = input.stream.length;
    panel.hidden = false; resultCard.hidden = true;
    start.setAttribute("aria-expanded", "true");
    start.textContent = "Exit debugger";
    if (document.activeElement === start) focusAfterStep = next;
    el("debug-status").textContent = "Starting…";
    el("debug-location").textContent = el("debug-last").textContent = el("debug-help").textContent = "";
    el("debug-instruction").hidden = el("debug-state").hidden = true;
    panel.dataset.state = "loading";
    controls(true);
    try {
      const current = new Worker(new URL("./play-worker.mjs", import.meta.url), {type:"module"});
      worker = current;
      current.onmessage = ({data}) => {
        if (worker !== current) return;
        if (data.debug) render(data.debug);
        else fail(data.error || "Reload the page to load the current debugger.");
      };
      current.onerror = e => { if (worker === current) fail(e.message || "Could not load the interpreter."); };
      current.postMessage({...input, step:0});
    } catch (e) { fail(e.message); }
  }

  function request(step, automatic = false) {
    if (!worker) return;
    if (!automatic) setPlayback(false);
    const active = document.activeElement;
    focusAfterStep = [next, back, finish].includes(active) ? active : null;
    if (step === "end") el("debug-status").textContent = "Running to end…";
    controls(true);
    worker.postMessage({step});
  }
  back.onclick = () => request(snapshot.step - 1);
  next.onclick = () => request(snapshot.step + 1);
  play.onclick = () => {
    if (playing) {
      setPlayback(false);
      controls(busy);
      if (busy) focusAfterStep = play;
    } else if (!busy && snapshot?.state === "paused") {
      setPlayback(true);
      controls(false);
      schedulePlayback();
    }
  };
  finish.onclick = () => request("end");
  el("debug-close").onclick = () => { close(); start.focus(); };
  return {open, close, isOpen: () => !panel.hidden};
}

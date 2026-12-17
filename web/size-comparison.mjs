import {SCRIPT_LANGUAGES, smallestScripts} from "./script-sizes.mjs";

const filter = document.getElementById("comparison-filter");
const status = document.getElementById("comparison-status");
const records = document.getElementById("comparison-records");
const grid = document.getElementById("comparison-grid");
const number = new Intl.NumberFormat("en-US");
const percent = new Intl.NumberFormat("en-US", {style: "percent", signDisplay: "exceptZero", maximumFractionDigits: 1});

function rowHeading(row, label, scope = "row") {
  const heading = document.createElement("th");
  heading.scope = scope;
  heading.append(label);
  row.append(heading);
  return heading;
}

function programSizes(row, {script, taggedProgram}, smallest) {
  const cell = row.insertCell();
  const raw = document.createElement("span");
  const tagged = document.createElement("span");
  raw.textContent = number.format(script);
  tagged.textContent = taggedProgram === undefined ? "—" : number.format(taggedProgram);
  raw.classList.toggle("size-winner", script === smallest);
  tagged.classList.toggle("size-winner", taggedProgram !== undefined && taggedProgram === smallest);
  cell.append(raw, " → ", tagged);
  if (taggedProgram !== undefined) {
    const difference = taggedProgram - script;
    const change = document.createElement("small");
    change.textContent = percent.format(difference / script);
    if (difference) {
      const style = difference < 0 ? "size-smaller" : "size-larger";
      tagged.classList.add(style);
      change.classList.add(style);
    }
    cell.append(change);
  }
}

function showExamples(groups) {
  for (const body of [...grid.tBodies]) body.remove();
  records.replaceChildren();
  const totals = SCRIPT_LANGUAGES.map(() => ({wins: 0, ties: 0, losses: 0, shrunk: 0, measured: 0}));
  let shown = 0;
  let compared = 0;

  for (const [group, all] of groups) {
    if (filter.value && filter.value !== "ranked" && filter.value !== group) continue;
    const entries = filter.value === "ranked" ? all.filter(({comparisonEligible}) => comparisonEligible) : all;
    if (!entries.length) continue;
    const section = grid.createTBody();
    rowHeading(section.insertRow(), group, "rowgroup").colSpan = 5;
    for (const {id, label, comparisonEligible, sizes} of entries) {
      shown++;
      const row = section.insertRow();
      const link = document.createElement("a");
      link.href = `playground.html?example=${encodeURIComponent(id)}`;
      link.textContent = label;
      rowHeading(row, link);
      const {bytes, winners} = smallestScripts(sizes);
      for (const size of sizes) programSizes(row, size, comparisonEligible ? bytes : undefined);
      const winner = row.insertCell();
      if (!comparisonEligible) {
        winner.textContent = "Unranked";
        continue;
      }
      const winningNames = SCRIPT_LANGUAGES.filter((_, index) => winners[index]);
      winner.className = "comparison-winner";
      winner.textContent = winningNames.join(" and ");
      const detail = document.createElement("small");
      detail.textContent = winningNames.length > 1 ? `${number.format(bytes)} B each (tie)` : `${number.format(bytes)} B`;
      winner.append(detail);

      compared++;
      for (const [index, total] of totals.entries()) {
        if (!winners[index]) total.losses++;
        else if (winningNames.length > 1) total.ties++;
        else total.wins++;
        const {script, taggedProgram} = sizes[index];
        if (taggedProgram === undefined) continue;
        total.measured++;
        if (taggedProgram < script) total.shrunk++;
      }
    }
  }

  for (const [index, {wins, ties, losses, shrunk, measured}] of totals.entries()) {
    const row = records.insertRow();
    rowHeading(row, SCRIPT_LANGUAGES[index]);
    for (const count of [wins, ties, losses]) row.insertCell().textContent = number.format(count);
    row.insertCell().textContent = `${number.format(shrunk)} of ${number.format(measured)}`;
  }
  document.getElementById("language-records").hidden = compared === 0;
  status.textContent = `${number.format(shown)} ${shown === 1 ? "example" : "examples"} · ${number.format(compared)} language comparisons`;
}

async function loadExamples() {
  try {
    const response = await fetch(new URL("wasm/examples.json", import.meta.url));
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    const catalog = await response.json();
    const groups = new Map();
    for (const entry of catalog) {
      if (!groups.has(entry.group)) groups.set(entry.group, []);
      groups.get(entry.group).push(entry);
    }
    const options = document.getElementById("comparison-groups");
    for (const group of groups.keys()) options.append(new Option(group, group));
    showExamples(groups);
    filter.disabled = false;
    filter.addEventListener("change", () => showExamples(groups));
    document.getElementById("example-sizes").hidden = false;
  } catch (error) {
    status.textContent = `Could not load the script sizes. ${error.message}`;
  }
}

loadExamples();

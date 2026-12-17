import {SCRIPT_LANGUAGES, witnessPlacements} from "./witness-sizes.mjs";

const filter = document.getElementById("comparison-filter");
const status = document.getElementById("comparison-status");
const records = document.getElementById("comparison-records");
const grid = document.getElementById("comparison-grid");
const number = new Intl.NumberFormat("en-US");
const percent = new Intl.NumberFormat("en-US", {style: "percent", signDisplay: "exceptZero", maximumFractionDigits: 1});
const places = ["1st", "2nd", "3rd"];

function rowHeading(row, label, scope = "row") {
  const heading = document.createElement("th");
  heading.scope = scope;
  heading.append(label);
  row.append(heading);
  return heading;
}

function witnessSizes(row, size, placement) {
  const cell = row.insertCell();
  if (!size) {
    cell.textContent = "No measurement";
    cell.className = "size-unavailable";
    return;
  }
  const {witness, taggedWitness, script, taggedProgram, framing, taggedFraming, witnessData} = size;
  const raw = document.createElement("span");
  const tagged = document.createElement("span");
  raw.textContent = number.format(witness);
  tagged.textContent = taggedWitness === undefined ? "—" : number.format(taggedWitness);
  if (placement?.place === 1) {
    raw.classList.toggle("size-winner", witness === placement.bytes);
    tagged.classList.toggle("size-winner", taggedWitness === placement.bytes);
  }
  cell.append(raw, " → ", tagged);
  const detail = document.createElement("small");
  if (placement) detail.textContent = places[placement.place - 1];
  if (taggedWitness !== undefined) {
    const difference = taggedWitness - witness;
    const change = document.createElement("span");
    change.textContent = percent.format(difference / witness);
    if (difference) {
      const style = difference < 0 ? "size-smaller" : "size-larger";
      tagged.classList.add(style);
      change.classList.add(style);
    }
    detail.append(placement ? " · " : "", change);
  }
  if (detail.textContent) cell.append(detail);

  const breakdown = document.createElement("dl");
  breakdown.className = "witness-breakdown";
  for (const [label, bytes, compressed] of [
    ["Program", script, taggedProgram],
    ["Framing", framing, taggedFraming],
    ["Witness data", witnessData],
  ]) {
    const term = document.createElement("dt");
    term.textContent = label;
    const value = document.createElement("dd");
    value.textContent = number.format(bytes);
    if (compressed !== undefined && compressed !== bytes) value.append(" → ", number.format(compressed));
    breakdown.append(term, value);
  }
  cell.append(breakdown);
}

function showExamples(groups) {
  for (const body of [...grid.tBodies]) body.remove();
  records.replaceChildren();
  const totals = SCRIPT_LANGUAGES.map(() => ({places: [0, 0, 0], shrunk: 0, measured: 0}));
  let shown = 0;
  let compared = 0;
  let includesStudy = false;

  for (const [group, all] of groups) {
    if (filter.value && filter.value !== "ranked" && filter.value !== group) continue;
    const entries = filter.value === "ranked" ? all.filter(({comparisonEligible}) => comparisonEligible) : all;
    if (!entries.length) continue;
    const section = grid.createTBody();
    rowHeading(section.insertRow(), group, "rowgroup").colSpan = 5;
    for (const {id, label, comparisonEligible, sizes, study} of entries) {
      shown++;
      includesStudy ||= Boolean(study);
      const row = section.insertRow();
      const link = document.createElement("a");
      link.href = study ?? `playground.html?example=${encodeURIComponent(id)}`;
      link.textContent = label;
      rowHeading(row, link);
      const placements = comparisonEligible ? witnessPlacements(sizes) : [];
      sizes.forEach((size, index) => witnessSizes(row, size, placements[index]));
      const winner = row.insertCell();
      if (!comparisonEligible) {
        winner.textContent = "Unranked";
        continue;
      }
      const winningNames = SCRIPT_LANGUAGES.filter((_, index) => placements[index]?.place === 1);
      const {bytes} = placements.find(placement => placement?.place === 1);
      winner.className = "comparison-winner";
      winner.textContent = winningNames.join(" and ");
      const detail = document.createElement("small");
      detail.textContent = winningNames.length > 1 ? `${number.format(bytes)} B each (tie)` : `${number.format(bytes)} B`;
      winner.append(detail);

      compared++;
      for (const [index, total] of totals.entries()) {
        const placement = placements[index];
        if (!placement) continue;
        total.places[placement.place - 1]++;
        const {witness, taggedWitness} = sizes[index];
        if (taggedWitness === undefined) continue;
        total.measured++;
        if (taggedWitness < witness) total.shrunk++;
      }
    }
  }

  for (const [index, {places: counts, shrunk, measured}] of totals.entries()) {
    const row = records.insertRow();
    rowHeading(row, SCRIPT_LANGUAGES[index]);
    for (const count of counts) row.insertCell().textContent = number.format(count);
    row.insertCell().textContent = measured ? `${number.format(shrunk)} of ${number.format(measured)}` : "—";
  }
  document.getElementById("language-records").hidden = compared === 0;
  document.getElementById("stwo-note").hidden = !includesStudy;
  const exampleCount = `${number.format(shown)} ${shown === 1 ? "example" : "examples"}`;
  status.textContent = `${exampleCount} · ${number.format(compared)} ranked`;
}

async function loadExamples() {
  try {
    const lists = await Promise.all(["wasm/examples.json", "equivalents/benchmarks.json"].map(async path => {
      const response = await fetch(new URL(path, import.meta.url));
      if (!response.ok) throw new Error(`HTTP ${response.status}`);
      return response.json();
    }));
    const groups = new Map();
    for (const entry of lists.flat()) {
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
    status.textContent = `Could not load the witness sizes. ${error.message}`;
  }
}

loadExamples();

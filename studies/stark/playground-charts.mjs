// Render the same comparison for GitHub, the proposal guide and offline use.
const names = ["RegScript", "GSR"];
const profiles = {
  "4HALF": "4HALF", "Zstd-20": "Zstd 20", "Zstd-20-32KiB": "Zstd 20 · 32 KiB",
  "Zstd-20-16KiB": "Zstd 20 · 16 KiB", "LZMA1-192KiB": "LZMA1 · 192 KiB",
  "LZMA1-16KiB": "LZMA1 · 16 KiB", "Brotli-11": "Brotli 11", DEFLATE: "DEFLATE 12", "LZ4-HC-12": "LZ4-HC 12",
};
const files = ["playground-codecs.csv", "playground-timings.csv", "gsr-codecs.csv", "gsr-timings.csv"];
const limits = [128, 256, 1024, 8192, Infinity];
const labels = ["Under 128 B", "128–255 B", "256–1,023 B", "1,024–8,191 B", "8,192 B and up"];
const band = n => limits.findIndex(limit => n < limit);
const framed = n => n + (n < 253 ? 1 : n <= 65535 ? 3 : 5);

// The two benchmark writers emit simple, unquoted identifiers and integers.
function rows(csv) {
  const [header, ...lines] = csv.trim().split(/\r?\n/).map(line => line.split(","));
  if (csv.includes('"') || lines.some(line => line.length !== header.length)) throw Error("Unexpected CSV fields");
  return lines.map(line => Object.fromEntries(header.map((key, i) => [key, line[i]])));
}

function read(sizes, times) {
  const ns = new Map(rows(times).map(r => [r.example + "/" + r.measurement, r]));
  const programs = new Map();
  for (const r of rows(sizes)) {
    if (r.kind !== "signed" && r.kind !== "introspection") continue;
    const key = r.duplicate_of || r.example;
    const n = +r.program_bytes, w = +r.witness_bytes;
    const program = {n, w};
    for (const k of Object.keys(profiles)) {
      const candidate = +r[k], physical = w - framed(n) + framed(candidate);
      const encode = +ns.get(key + "/encode_ns")[k], decode = +ns.get(key + "/decode_ns")[k];
      if (!(candidate > 0 && encode > 0 && decode > 0)) throw Error("Incomplete measurement for " + r.example);
      // The driver checked funding for every shorter RegScript candidate.
      const reason = candidate >= n ? "raw" : n > 16 * physical ? "limit" : "";
      program[k] = {reason, candidate, physical, encode, decode};
    }
    programs.set(r.example, program);
  }
  return programs;
}

function paired(data) {
  const reg = read(data[0], data[1]), gsr = read(data[2], data[3]);
  reg.delete("secp256k1-explicit"); // The catalog has no translation for this case.
  if (reg.size !== gsr.size || [...reg.keys()].some(id => !gsr.has(id))) throw Error("Mismatched examples");
  return [...reg].map(([id, program]) => ({id, programs: [program, gsr.get(id)]}));
}

// The guide supplies a live theme. Standalone SVGs keep their own palette.
const paint = (name, fallback) => typeof document === "undefined" ? fallback : `var(--${name}, ${fallback})`;
const ink = paint("ink", "#172b40"), muted = paint("muted", "#506478"), rail = paint("line", "#e4ebf1");
const primary = paint("accent", "#2659aa"), secondary = paint("success", "#007565"), tertiary = paint("amber", "#874683");
const fmt = n => n.toLocaleString("en-US", {maximumFractionDigits: 1});
const esc = s => String(s).replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");
const text = (x, y, s, size = 15, fill = ink, weight = 400, anchor = "start") =>
  `<text x="${x}" y="${y}" font-size="${size}" fill="${fill}" font-weight="${weight}" text-anchor="${anchor}">${esc(s)}</text>`;
const right = (x, y, s, size, fill, weight) => text(x, y, s, size, fill, weight, "end");
const rect = (x, y, width, height, color) =>
  `<rect x="${x}" y="${y}" width="${width}" height="${height}" fill="${color}"/>`;
function bar(x, y, width, fraction, color, height) {
  return rect(x, y, width, height, rail) + (fraction ? rect(x, y, (width * fraction).toFixed(2), height, color) : "");
}

function svg(title, height, parts) {
  return `<svg xmlns="http://www.w3.org/2000/svg" role="img" viewBox="0 0 1120 ${height}" font-family="Arial, sans-serif">
<title>${esc(title)}</title>
${rect(0, 0, 1120, height, paint("surface", "#fff"))}
${text(30, 46, title, 29, ink, 700)}
${parts.join("\n")}
</svg>\n`;
}

function summary(pairs) {
  const columns = [["4HALF", primary], ["Zstd-20", secondary], ["LZMA1-192KiB", tertiary]];
  const parts = [text(30, 77, "Each spend has equal weight. Bars show the mean percentage saved within each size range. Raw counts as zero.", 17, muted)];
  let y = 125;
  for (const [i, lang] of names.entries()) {
    const programs = pairs.map(p => p.programs[i]);
    parts.push(text(30, y, lang, 22, ink, 700) + right(246, y, "Cases", 15, muted, 600));
    columns.forEach(([k, color], j) => parts.push(text(290 + 276 * j, y, profiles[k], 18, color, 700)));
    y += 15;
    for (const [b, label] of labels.entries()) {
      const group = programs.filter(p => band(p.n) === b);
      if (!group.length) continue;
      let row = rect(30, y, 1058, 1, rail) + text(30, y + 29, label, 17) + right(246, y + 29, group.length, 17, muted);
      columns.forEach(([k, color], j) => {
        const mean = group.reduce((sum, p) => sum + (p[k].reason ? 0 : 1 - p[k].candidate / p.n), 0) / group.length;
        const x = 290 + j * 276;
        row += bar(x, y + 16, 175, mean, color, 14) + right(x + 245, y + 29, mean ? (mean * 100).toFixed(1) + "%" : "0%", 17, ink, 600);
      });
      parts.push(row);
      y += 46;
    }
    y += 46;
  }
  parts.push(rect(30, y - 29, 1058, 1, rail),
    text(30, y + 3, "All four large GSR examples stay raw. The tested streams make the witness too small for the 16× expansion limit.", 16, muted));
  return svg("Program savings by original size", y + 32, parts);
}

function detail(pairs, codec, metric, sort) {
  const witness = metric === "witness";
  const parts = [text(30, 76, "Bars show the fraction saved, from 0 to 100%. Encode and decode times include candidates that stay raw.", 16, muted),
    text(30, 101, "Raw means no size gain. Limit means a smaller item would exceed the 16× expansion bound.", 16, muted)];
  let y = 128;
  for (const [b, label] of labels.entries()) {
    const group = pairs.filter(p => band(p.programs[sort].n) === b).sort((a, b) => a.programs[sort].n - b.programs[sort].n);
    if (!group.length) continue;
    parts.push(rect(20, y, 1080, 35, paint("tint", "#eaf0f6")) + text(30, y + 23, names[sort] + "  ·  " + label, 16, ink, 700));
    for (const [i, lang] of names.entries()) {
      const x = 290 + i * 405;
      parts.push(text(x + 5, y + 23, lang, 16, i ? secondary : primary, 700)
        + ["Raw B", "After B", "Saved", "Enc µs", "Dec ns"].map((s, j) =>
          right(x + [55, 124, 257, 329, 395][j], y + 57, s, 14, muted, 600)).join(""));
    }
    parts.push(text(30, y + 57, "Example", 14, muted, 600));
    y += 65;
    for (const [index, {id, programs}] of group.entries()) {
      let row = (index % 2 ? rect(20, y, 1080, 29, paint("paper", "#f6f8fa")) : "") + text(30, y + 20, id, 14);
      for (const [i, p] of programs.entries()) {
        const x = 290 + i * 405, m = p[codec], before = witness ? p.w : p.n;
        const after = witness ? m.physical : m.candidate;
        const saving = m.reason ? 0 : 1 - after / before;
        const color = i ? secondary : primary;
        row += right(x + 55, y + 20, fmt(before), 14) +
          right(x + 124, y + 20, m.reason || fmt(after), 14, m.reason === "limit" ? paint("amber", "#a44900") : m.reason ? muted : color, 600) +
          bar(x + 139, y + 10, 64, saving, color, 10) +
          right(x + 257, y + 20, saving ? fmt(100 * saving) + "%" : "0%", 14, saving ? ink : muted) +
          right(x + 329, y + 20, fmt(m.encode / 1000), 14) + right(x + 395, y + 20, fmt(m.decode), 14);
      }
      parts.push(row);
      y += 29;
    }
    y += 16;
  }
  return svg(profiles[codec] + (witness ? "  ·  Full witness savings" : "  ·  Program savings") + " by example", y + 8, parts);
}

if (typeof document === "undefined") {
  const {readFileSync, writeFileSync, mkdirSync} = await import("node:fs");
  const readFile = file => readFileSync(new URL(file, import.meta.url), "utf8");
  const data = files.map(readFile), pairs = paired(data);
  mkdirSync("build", {recursive: true});
  writeFileSync("build/playground-bands.svg", summary(pairs));
  writeFileSync("build/playground-pairs.svg", detail(pairs, "4HALF", "program", 1));
  // The offline copy can be opened from disk without a server or external resources.
  const code = readFile("playground-charts.mjs");
  const html = readFile("playground-view.html").replace('src="playground-charts.mjs">', () =>
    `>const embedded = ${JSON.stringify(data).replaceAll("<", "\\u003c")};\n${code}`);
  writeFileSync("build/playground-view.html", html);
} else {
  const data = typeof embedded === "undefined" ? await Promise.all(files.map(async file => {
    const response = await fetch(file);
    if (!response.ok) throw Error("Could not read " + file);
    return response.text();
  })) : embedded;
  const pairs = paired(data);
  const el = id => document.getElementById(id);
  el("bands").innerHTML = summary(pairs);
  for (const [id, name] of Object.entries(profiles)) el("profile").add(new Option(name, id));
  function render() {
    const shown = pairs.filter(p => p.id.includes(el("filter").value.trim().toLowerCase()));
    el("status").textContent = `Showing ${shown.length} of ${pairs.length} paired spends. Each group uses the original program size.`;
    el("pairs").innerHTML = shown.length ? detail(shown, el("profile").value, el("metric").value, +el("sort").value) : "";
  }
  document.querySelector("main nav").addEventListener("input", render);
  render();
}

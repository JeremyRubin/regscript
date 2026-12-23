const query = new URLSearchParams(location.search).get("q")?.trim() || "";
document.querySelector("input[name=q]").value = query;
const status = document.querySelector("#status");

function showResults(entries) {
  const phrase = query.toLowerCase();
  const terms = [...new Set(phrase.split(/\s+/))];
  const matches = [];
  for (const entry of entries) {
    const title = entry.title.toLowerCase();
    const body = entry.body.toLowerCase();
    if (!terms.every(term => title.includes(term) || body.includes(term))) continue;
    const score = title === phrase ? terms.length + 1 : terms.filter(term => title.includes(term)).length;
    const term = terms.find(term => !title.includes(term));
    const offset = term ? Math.max(0, body.indexOf(term) - 60) : 0;
    let excerpt = entry.body.slice(offset, offset + 180);
    if (offset) excerpt = "…" + excerpt.replace(/^\S{0,30}\s/, "");
    if (offset + 180 < entry.body.length) excerpt = excerpt.replace(/\s\S{0,30}$/, "") + "…";
    matches.push({entry, score, excerpt});
  }
  matches.sort((a, b) => b.score - a.score || a.entry.title.localeCompare(b.entry.title));
  const list = document.querySelector("#results");
  for (const {entry, excerpt} of matches) {
    const item = document.createElement("li");
    const link = document.createElement("a");
    link.href = entry.url;
    link.textContent = entry.title;
    const path = document.createElement("small");
    path.textContent = entry.url;
    const snippet = document.createElement("p");
    snippet.textContent = excerpt;
    item.append(link, path, snippet);
    list.append(item);
  }
  status.textContent = matches.length
    ? matches.length + (matches.length === 1 ? " matching page" : " matching pages")
    : "No matching pages.";
  document.querySelector("#suggestions").hidden = matches.length > 0;
}

if (query) {
  status.textContent = "Searching…";
  try {
    const response = await fetch("search-index.json");
    if (!response.ok) throw new Error("Search index unavailable");
    showResults(await response.json());
  } catch {
    status.textContent = "Couldn’t load search results. Reload to try again.";
  }
}

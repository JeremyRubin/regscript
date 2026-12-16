const query = new URLSearchParams(location.search).get("q")?.trim() || "";
document.querySelector("input[name=q]").value = query;
const status = document.querySelector("#status");

function showResults(entries) {
  const terms = [...new Set(query.toLowerCase().split(/\s+/))];
  const matches = [];
  for (const entry of entries) {
    const title = entry.title.toLowerCase();
    const body = entry.body.toLowerCase();
    if (!terms.every(term => title.includes(term) || body.includes(term))) continue;
    const score = terms.filter(term => title.includes(term)).length;
    const offset = Math.max(0, body.indexOf(terms[0]) - 60);
    matches.push({entry, score, offset});
  }
  matches.sort((a, b) => b.score - a.score || a.entry.title.localeCompare(b.entry.title));
  const list = document.querySelector("#results");
  for (const {entry, offset} of matches) {
    const item = document.createElement("li");
    const link = document.createElement("a");
    link.href = entry.url;
    link.textContent = entry.title;
    const snippet = document.createElement("p");
    snippet.textContent = (offset ? "…" : "") + entry.body.slice(offset, offset + 180)
      + (offset + 180 < entry.body.length ? "…" : "");
    item.append(link, snippet);
    list.append(item);
  }
  status.textContent = matches.length
    ? matches.length + (matches.length === 1 ? " matching page" : " matching pages")
    : "No matching pages.";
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

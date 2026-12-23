class SiteHeader extends HTMLElement {
  connectedCallback() {
    const base = this.getAttribute("base") || "./";
    const active = this.getAttribute("active");
    const links = [
      ["overview", "Overview", "index.html"],
      ["learn", "Learn", "posts/index.html"],
      ["drafts", "Draft BIPs", "guide/index.html"],
      ["playground", "Playground", "playground.html"],
    ];
    const searchIcon = `<svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor"
      stroke-width="1.8" stroke-linecap="round" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="m15.5 15.5 5 5"/></svg>`;
    this.innerHTML = `<a class="skip" href="#main">Skip to content</a>
      <header class="site-header"><div class="shell nav-row">
      <a class="brand" href="${base}index.html"><img src="${base}icon.svg" alt="" width="32" height="32">RegScript</a>
      <nav aria-label="Main navigation">${links.map(([id, title, path]) => `<a ${id === active ? 'aria-current="page"' : ''} href="${base}${path}">${title}</a>`).join("")}</nav>
      <div class="utilities">
      ${active === "search" ? "" : `
        <form action="${base}search.html" role="search">
          <label>${searchIcon}<input type="search" name="q" aria-label="Search docs" placeholder="Search docs">
          <kbd>${/Mac/.test(navigator.platform) ? "⌘ K" : "Ctrl K"}</kbd></label>
        </form>
        <a href="${base}search.html" class="compact-search" aria-label="Search docs">${searchIcon}</a>`}
      <a href="https://github.com/JeremyRubin/regscript" aria-label="RegScript on GitHub" title="RegScript on GitHub">
        <svg width="21" height="21" viewBox="0 0 16 16" fill="currentColor" aria-hidden="true">
          <path d="M8 0a8 8 0 0 0-2.53 15.59c.4.07.55-.17.55-.39v-1.49c-2.23.49-2.7-.95-2.7-.95-.36-.93-.89-1.17-.89-1.17-.73-.5.05-.49.05-.49.8.06 1.23.83 1.23.83.72 1.22 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.65-.89-3.65-3.96 0-.87.31-1.59.82-2.15-.08-.2-.35-1.02.08-2.12 0 0 .67-.21 2.2.82a7.6 7.6 0 0 1 4 0c1.53-1.03 2.2-.82 2.2-.82.43 1.1.16 1.92.08 2.12.51.56.82 1.28.82 2.15 0 3.08-1.87 3.75-3.66 3.95.29.25.55.74.55 1.49v2.2c0 .22.15.46.55.39A8 8 0 0 0 8 0Z"/>
        </svg>
      </a>
      <button type="button" class="theme">
        <svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor"
             stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
          <path class="moon" d="M21 12.8A9 9 0 1 1 11.2 3a7 7 0 0 0 9.8 9.8Z"/>
          <g class="sun">
            <circle cx="12" cy="12" r="4"/>
            <path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/>
          </g>
        </svg>
      </button>
      </div></div></header>`;
    const search = document.querySelector('input[name="q"]');
    document.addEventListener("keydown", event => {
      if (!(event.ctrlKey || event.metaKey) || event.key.toLowerCase() !== "k" || event.altKey || event.shiftKey) return;
      if (event.target.closest("textarea, [contenteditable]")) return;
      event.preventDefault();
      if (search.getClientRects().length) {
        search.focus();
        search.select();
      } else {
        this.querySelector(".compact-search").click();
      }
    });
    const theme = this.querySelector(".theme");
    const root = document.documentElement;
    const system = matchMedia("(prefers-color-scheme: dark)");
    function updateButton() {
      const current = root.style.colorScheme || (system.matches ? "dark" : "light");
      theme.dataset.next = current === "dark" ? "light" : "dark";
      theme.title = `Switch to ${theme.dataset.next} mode`;
      theme.setAttribute("aria-label", theme.title);
    }
    updateButton();
    system.addEventListener("change", updateButton);
    theme.addEventListener("click", () => {
      root.style.colorScheme = theme.dataset.next;
      updateButton();
      try {
        localStorage.setItem("regscript.theme", root.style.colorScheme);
      } catch (error) {
        if (!["SecurityError", "QuotaExceededError"].includes(error.name)) throw error;
      }
    });
  }
}

class SiteFooter extends HTMLElement {
  connectedCallback() {
    const base = this.getAttribute("base") || "./";
    this.innerHTML = `<footer class="site-footer"><div class="shell footer-row">
      <a class="brand" href="${base}index.html"><img src="${base}icon.svg" alt="" width="23" height="23">RegScript</a>
      <a href="${base}guide/index.html">Draft BIPs</a>
      <a href="${base}size-comparison.html">Witness sizes</a>
      <a href="https://github.com/JeremyRubin/regscript">GitHub ↗</a>
      <a href="#top">Back to top ↑</a>
      </div></footer>`;
  }
}
customElements.define("rs-header", SiteHeader);
customElements.define("rs-footer", SiteFooter);

// Keep the listing selectable. The preview lives outside its code block.
const definitionLinks = document.querySelectorAll("a[data-definition]");
if (definitionLinks.length) {
  const preview = document.createElement("div");
  preview.className = "definition-preview";
  preview.id = "definition-preview";
  preview.setAttribute("role", "tooltip");
  preview.hidden = true;
  document.body.append(preview);
  let current;
  function hidePreview() {
    current?.removeAttribute("aria-describedby");
    current = null;
    preview.hidden = true;
  }
  function positionPreview() {
    const rect = current.getBoundingClientRect();
    if (rect.bottom <= 0 || rect.top >= innerHeight || rect.right <= 0 || rect.left >= innerWidth) {
      hidePreview();
      return;
    }
    const left = Math.min(rect.left, innerWidth - preview.offsetWidth - 8);
    const top = rect.bottom + preview.offsetHeight > innerHeight ? rect.top - preview.offsetHeight : rect.bottom;
    preview.style.left = Math.max(8, left) + "px";
    preview.style.top = Math.max(0, top) + "px";
  }
  function showPreview(link) {
    hidePreview();
    current = link;
    preview.textContent = link.dataset.definition;
    preview.hidden = false;
    link.setAttribute("aria-describedby", preview.id);
    positionPreview();
  }
  for (const link of definitionLinks) {
    link.addEventListener("focus", () => showPreview(link));
    link.addEventListener("blur", hidePreview);
    link.addEventListener("pointerenter", event => {
      if (event.pointerType === "mouse") showPreview(link);
    });
    link.addEventListener("pointerleave", event => {
      if (event.relatedTarget !== preview && link !== document.activeElement) hidePreview();
    });
  }
  preview.addEventListener("pointerleave", hidePreview);
  document.addEventListener("keydown", event => {
    if (event.key === "Escape") hidePreview();
  });
  window.addEventListener("scroll", () => {
    if (!current) return;
    // Focusing an opcode can scroll it into view before the reader sees the preview.
    if (current === document.activeElement) positionPreview();
    else hidePreview();
  }, true);
  window.addEventListener("resize", hidePreview);
}

for (const heading of document.querySelectorAll(".draft-body :is(h2,h3,h4,h5,h6)[id], .guide-body h2[id]")) {
  const anchor = document.createElement("a");
  anchor.className = "permalink";
  anchor.href = "#" + heading.id;
  anchor.setAttribute("aria-label", "Link to " + heading.textContent);
  heading.append(anchor);
}

for (const code of document.querySelectorAll('.draft-body pre > code[class^="language-"]:not(.language-text)')) {
  const bar = document.createElement("div");
  bar.className = "listing-bar";
  bar.textContent = code.className.slice("language-".length);
  code.parentElement.before(bar);
  if (!navigator.clipboard) continue;

  const copy = document.createElement("button");
  copy.type = "button";
  copy.textContent = "Copy";
  copy.setAttribute("aria-live", "polite");
  copy.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(code.textContent);
      copy.textContent = "Copied";
    } catch (error) {
      if (error.name !== "NotAllowedError") throw error;
      window.getSelection().selectAllChildren(code);
      copy.textContent = "Selected";
    }
    setTimeout(() => { copy.textContent = "Copy"; }, 1600);
  });
  bar.append(copy);
}

const contents = document.querySelector(".guide-contents");
if (contents) {
  const compact = matchMedia("(max-width: 56rem)");
  function setLayout() {
    contents.open = !compact.matches;
  }
  setLayout();
  compact.addEventListener("change", setLayout);

  const links = [...contents.querySelectorAll("a")];
  const sections = links.map(link => document.getElementById(link.getAttribute("href").slice(1)));
  const header = document.querySelector("rs-header");
  let current;
  function markSection() {
    const top = Math.max(0, header.getBoundingClientRect().bottom) + 40;
    const atEnd = scrollY > 0 && scrollY + innerHeight >= document.documentElement.scrollHeight - 1;
    const index = atEnd ? links.length - 1 : sections.findLastIndex(section => section.getBoundingClientRect().top <= top);
    const next = links[Math.max(0, index)];
    if (current === next) return;
    current?.removeAttribute("aria-current");
    next.setAttribute("aria-current", "location");
    current = next;
  }
  markSection();
  window.addEventListener("scroll", markSection, {passive: true});
  window.addEventListener("resize", markSection);
}

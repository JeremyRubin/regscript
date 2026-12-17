class SiteHeader extends HTMLElement {
  connectedCallback() {
    const base = this.getAttribute("base") || "./";
    const active = this.getAttribute("active");
    const links = [
      ["learn", "Learn", "posts/index.html"],
      ["drafts", "Draft BIPs", "guide/index.html"],
      ["playground", "Playground", "playground.html"],
      ["search", "Search", "search.html"],
    ];
    this.innerHTML = `<a class="skip" href="#main">Skip to content</a>
      <header class="site-header"><div class="shell nav-row">
      <a class="brand" href="${base}index.html"><img src="${base}icon.svg" alt="" width="32" height="32">Register Script</a>
      <nav aria-label="Main navigation">${links.map(([id, title, path]) => `<a ${id === active ? 'aria-current="page"' : ''} href="${base}${path}">${title}</a>`).join("")}</nav>
      <button type="button" class="theme">
        <svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor"
             stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
          <path class="moon" d="M20.8 13.4A9 9 0 0 1 10.6 3.2a7.4 7.4 0 0 0 10.2 10.2Z"/>
          <g class="sun">
            <circle cx="12" cy="12" r="4"/>
            <path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/>
          </g>
        </svg>
      </button>
      </div></header>`;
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
    this.innerHTML = `<footer class="site-footer"><div class="shell footer-row"><span>Register Script <span class="foot-detail">/ P2MR proposal suite</span></span>
      <a href="${base}guide/index.html">Draft BIPs</a></div></footer>`;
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

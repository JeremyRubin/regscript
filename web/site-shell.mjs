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
      <select class="theme" aria-label="Color theme">
        <option value="">System</option>
        <option value="light">Light</option>
        <option value="dark">Dark</option>
      </select>
      </div></header>`;
    const theme = this.querySelector(".theme");
    const root = document.documentElement;
    theme.value = root.style.colorScheme;
    theme.addEventListener("change", () => {
      root.style.colorScheme = theme.value;
      try {
        if (theme.value) localStorage.setItem("regscript.theme", theme.value);
        else localStorage.removeItem("regscript.theme");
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

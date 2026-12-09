class SiteHeader extends HTMLElement {
  connectedCallback() {
    const base = this.getAttribute("base") || "./";
    const active = this.getAttribute("active");
    const links = [
      ["overview", "Overview", "index.html"],
      ["drafts", "Drafts", "guide/index.html"],
      ["playground", "Playground", "playground.html"],
      ["introspection", "Introspection", "guide/text/web/editor/introspection.html"],
      ["safety", "Proving Safety", "proving-safety.html"],
      ["articles", "Articles", "posts/index.html"],
    ];
    this.innerHTML = `<a class="skip" href="#main">Skip to content</a>
      <header class="site-header"><div class="shell nav-row">
      <a class="brand" href="${base}index.html"><span class="brand-mark" aria-hidden="true"><i></i><i></i><i></i></span>Register Script</a>
      <nav aria-label="Main navigation">${links.map(([id, title, path]) => `<a ${id === active ? 'aria-current="page"' : ''} href="${base}${path}">${title}</a>`).join("")}</nav>
      </div></header>`;
  }
}

class SiteFooter extends HTMLElement {
  connectedCallback() {
    const base = this.getAttribute("base") || "./";
    this.innerHTML = `<footer class="site-footer"><div class="shell footer-row"><span>Register Script <span class="foot-detail">/ P2MR proposal suite</span></span>
      <a href="${base}guide/index.html">Draft specifications</a></div></footer>`;
  }
}
customElements.define("rs-header", SiteHeader);
customElements.define("rs-footer", SiteFooter);

"""Build the portable GitHub Pages artifact from this proposal checkout."""

from hashlib import sha256
import json
from html import escape
from html.parser import HTMLParser
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

WEB = Path(__file__).resolve().parent
SUITE = WEB.parent
BUILD = SUITE / "build"


class SearchText(HTMLParser):
    def __init__(self):
        super().__init__()
        self.region = None
        self.title = []
        self.main = []
        self.front_matter = []

    def handle_starttag(self, tag, attrs):
        if tag in ("title", "main"):
            self.region = tag
        elif self.region == "main" and tag in ("nav", "details", "div"):
            name = dict(attrs).get("class")
            if (tag, name) in (("nav", "doc-links"), ("details", "guide-contents")):
                self.region = tag
            elif name == "draft-body":
                # Prefer excerpts from the article. Keep draft metadata and
                # runnable example names searchable after the article text.
                self.front_matter, self.main = self.main, []

    def handle_endtag(self, tag):
        if tag == self.region:
            self.region = "main" if tag in ("nav", "details") else None

    def handle_data(self, data):
        if self.region == "title":
            self.title.append(data)
        elif self.region == "main":
            self.main.append(data)


def write_search_index(site):
    entries = []
    for page in sorted(site.rglob("*.html")):
        if page == site / "search.html":
            continue
        parser = SearchText()
        parser.feed(page.read_text())
        parser.close()
        entries.append({
            "url": page.relative_to(site).as_posix(),
            "title": "".join(parser.title).removesuffix(" · Register Script"),
            "body": " ".join(" ".join(parser.main + parser.front_matter).split()),
        })
    (site / "search-index.json").write_text(json.dumps(entries, ensure_ascii=False))


def pin_runtime_assets(site):
    """Keep each demo, its proof source and runtime on the same cache generation."""
    assets = sorted((*site.glob("*.lean"), site / "theme.js",
                     site / "architecture.svg", site / "register-object.webp", site / "register-object.mp4",
                     *site.glob("*.mjs"), *site.glob("*.css"), *(site / "fonts").iterdir(),
                     *(site / "editor").glob("*.mjs"), *(site / "wasm").iterdir(),
                     *(site / "equivalents").iterdir()))
    digest = sha256()
    for asset in assets:
        digest.update(asset.relative_to(site).as_posix().encode() + b"\0")
        digest.update(sha256(asset.read_bytes()).digest())
    release = "play-" + digest.hexdigest()[:20]
    for asset in assets:
        target = site / release / asset.relative_to(site)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(asset, target)
    for page in (site / "index.html", site / "playground.html", site / "proving-safety.html", site / "size-comparison.html"):
        html = page.read_text()
        for asset in assets:
            name = asset.relative_to(site).as_posix()
            html = html.replace(f'="{name}"', f'="{release}/{name}"')
        page.write_text(html)


def main():
    BUILD.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=BUILD) as temporary:
        site = Path(temporary) / "pages"
        for name in (
            "icon.png", "icon.svg", "architecture.svg", "register-object.webp", "register-object.mp4", "music-box.mjs",
            "index.html", "playground.html", "proving-safety.html",
            "fonts/bodoni-moda.woff2", "fonts/bodoni-moda-italic.woff2",
            "fonts/geist.woff2", "fonts/geist-mono.woff2", "fonts/OFL.txt",
            "style.css", "playground.css", "proving-safety.css", "safety-demo.mjs",
            "theme.js", "site-shell.mjs", "search.html", "search.mjs", "playground.mjs", "play-worker.mjs",
            "debugger.mjs", "completion.css", "editor/code-buffer.mjs", "editor/completion.mjs", "delegation.mjs",
            "witness-sizes.mjs", "size-comparison.html", "size-comparison.css", "size-comparison.mjs",
            "guide/index.html", "guide/guide.css", "guide/book.svg", "guide/leaves.svg",
            "editor/assembly.mjs", "editor/alu-table.mjs", "editor/syntax.mjs", "wasm/runtime.mjs", "wasm/crypto.mjs",
            "editor/schedule-reads.mjs", "editor/schedule-codec.mjs", "editor/schedule.mjs",
            "scheduling.mjs", "schedule-worker.mjs", "schedule.css",
        ):
            target = site / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(WEB / name, target)
        proof_page = site / "proving-safety.html"
        template = proof_page.read_text()
        for name, marker in (
            ("SafetyDemo.lean", "<!-- checked-lean-example -->"),
            ("SignedSafetyDemo.lean", "<!-- checked-signed-example -->"),
            ("SLHSafetyDemo.lean", "<!-- checked-slh-example -->"),
        ):
            if template.count(marker) != 1:
                raise ValueError(f"{proof_page.name} must include one {marker}")
            source = site / name
            shutil.copyfile(SUITE / "lean/RegScript" / name, source)
            template = template.replace(marker, escape(source.read_text().removesuffix("\n")))
        proof_page.write_text(template)

        subprocess.run(["sh", WEB / "wasm/build.sh", site / "wasm/register.wasm"], check=True)
        subprocess.run(["sh", WEB / "wasm/schedule.sh", site / "wasm/schedule.wasm"], check=True)
        subprocess.run([sys.executable, "-B", WEB / "wasm/make_fixture.py", site / "wasm"], check=True)
        subprocess.run([sys.executable, "-B", WEB / "equivalents/build.py", site], check=True)
        subprocess.run(["ruby", WEB / "guide/build.rb", site], check=True)
        write_search_index(site)
        # Preserve bookmarks to the retired article without indexing it twice.
        (site / "posts/proving-the-regscript-verifier.html").write_text(
            '<!doctype html><meta charset="utf-8">\n'
            '<meta http-equiv="refresh" content="0; url=checking-the-regscript-binary.html">\n'
            '<title>How Lean checks the RegScript binary</title>\n'
            '<a href="checking-the-regscript-binary.html">How Lean checks the RegScript binary</a>\n'
        )
        pin_runtime_assets(site)
        (site / ".nojekyll").touch()
        # Only replace the previous generated site after all build steps pass.
        destination = BUILD / "pages"
        if destination.exists():
            destination.rename(Path(temporary) / "previous")
        site.rename(destination)
    print(f"Built {destination}")


if __name__ == "__main__":
    main()

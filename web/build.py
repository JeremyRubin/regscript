"""Build the portable GitHub Pages artifact from this proposal checkout."""

from hashlib import sha256
from html import escape
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

WEB = Path(__file__).resolve().parent
SUITE = WEB.parent
BUILD = SUITE / "build"


def pin_runtime_assets(site):
    """Keep each demo, its proof source and runtime on the same cache generation."""
    assets = sorted((*site.glob("*.lean"), *site.glob("*.mjs"), *site.glob("*.css"),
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
    for page in (site / "index.html", site / "playground.html", site / "proving-safety.html"):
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
            "icon.png", "index.html", "playground.html", "proving-safety.html",
            "style.css", "playground.css", "proving-safety.css", "safety-demo.mjs",
            "site-shell.mjs", "playground.mjs", "play-worker.mjs",
            "debugger.mjs", "completion.css", "editor/code-buffer.mjs", "editor/completion.mjs", "delegation.mjs",
            "guide/index.html", "guide/guide.css", "editor/assembly.mjs", "wasm/runtime.mjs", "wasm/crypto.mjs",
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
        subprocess.run([sys.executable, "-B", WEB / "wasm/make_fixture.py", site / "wasm"], check=True)
        subprocess.run([sys.executable, "-B", WEB / "equivalents/build.py", site], check=True)
        subprocess.run(["ruby", WEB / "guide/build.rb", site], check=True)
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

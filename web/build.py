"""Build the portable GitHub Pages artifact from this proposal checkout."""

from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

WEB = Path(__file__).resolve().parent
SUITE = WEB.parent
BUILD = SUITE / "build"


def pin_playground_assets(site):
    """Keep the editor, module worker and Wasm on the same cache generation."""
    page = site / "playground.html"
    assets = sorted((*site.glob("*.mjs"), *site.glob("*.css"),
                     *(site / "editor").glob("*.mjs"), *(site / "wasm").iterdir()))
    digest = sha256()
    for asset in assets:
        digest.update(asset.relative_to(site).as_posix().encode() + b"\0")
        digest.update(sha256(asset.read_bytes()).digest())
    release = "play-" + digest.hexdigest()[:20]
    for asset in assets:
        target = site / release / asset.relative_to(site)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(asset, target)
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
            "icon.png", "index.html", "playground.html", "style.css", "playground.css",
            "site-shell.mjs", "tree.mjs", "playground.mjs", "play-worker.mjs",
            "debugger.mjs", "completion.css", "editor/completion.mjs", "delegation.mjs",
            "guide/index.html", "guide/guide.css", "editor/assembly.mjs", "wasm/runtime.mjs", "wasm/crypto.mjs",
        ):
            target = site / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(WEB / name, target)

        subprocess.run(["sh", WEB / "wasm/build.sh", site / "wasm/register.wasm"], check=True)
        subprocess.run([sys.executable, "-B", WEB / "wasm/make_fixture.py", site / "wasm"], check=True)
        subprocess.run(["ruby", WEB / "guide/build.rb", site], check=True)
        pin_playground_assets(site)
        (site / ".nojekyll").touch()
        # Only replace the previous generated site after all build steps pass.
        destination = BUILD / "pages"
        if destination.exists():
            destination.rename(Path(temporary) / "previous")
        site.rename(destination)
    print(f"Built {destination}")


if __name__ == "__main__":
    main()

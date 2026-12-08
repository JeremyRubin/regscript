"""Build the portable GitHub Pages artifact from this proposal checkout."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

WEB = Path(__file__).resolve().parent
SUITE = WEB.parent
BUILD = SUITE / "build"


def main():
    BUILD.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=BUILD) as temporary:
        site = Path(temporary) / "pages"
        for name in (
            "icon.png", "index.html", "playground.html", "style.css", "playground.css",
            "site-shell.mjs", "tree.mjs", "playground.mjs", "play-worker.mjs",
            "debugger.mjs", "completion.css", "editor/completion.mjs",
            "guide/index.html", "guide/guide.css", "editor/assembly.mjs", "wasm/runtime.mjs", "wasm/crypto.mjs",
        ):
            target = site / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(WEB / name, target)

        subprocess.run(["ruby", WEB / "guide/build.rb", site], check=True)
        subprocess.run(["sh", WEB / "wasm/build.sh", site / "wasm/register.wasm"], check=True)
        subprocess.run([sys.executable, "-B", WEB / "wasm/make_fixture.py", site / "wasm"], check=True)
        (site / ".nojekyll").touch()
        # Only replace the previous generated site after all build steps pass.
        destination = BUILD / "pages"
        if destination.exists():
            destination.rename(Path(temporary) / "previous")
        site.rename(destination)
    print(f"Built {destination}")


if __name__ == "__main__":
    main()

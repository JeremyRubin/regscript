"""Feed incorrect, well-typed proposals to the actual proof files."""

from argparse import ArgumentParser
import json
import os
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

from hints import debug_link
from pipeline import LEAN, compile_module, replay
from sail.check import block_checks


def reject(work, module, theorem, library=None):
    path = work / f"{module}.lean"
    source = path.read_text().splitlines()
    search = [str(work)] if library is None else [str(work), str(library)]
    result = run(["lean", "-j2", "--json", "--tstack=400000", f"--root={work}", path],
                 cwd=LEAN, env={**os.environ, "LEAN_PATH": os.pathsep.join(search)}, capture_output=True, text=True)
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message["severity"] != "error":
            continue
        before = source[:message["pos"]["line"]]
        decl = next((s.removeprefix("private ") for s in reversed(before)
                     if s.startswith(("theorem ", "private theorem "))), "")
        if result.returncode == 1 and decl.startswith(f"theorem {theorem} ") and any(
                reason in message["data"] for reason in ("decide", "rfl")):
            print(f"Rejected by {module}.{theorem}", flush=True)
            return
    raise AssertionError(f"Expected rejection by {module}.{theorem}, got {result.returncode}\n{result.stdout[:500]}{result.stderr[:500]}")


def reject_stale_blocks(work, library):
    release = (LEAN / "RegScript/RV/Verifier/Image.lean").read_text()
    first = re.search(r"^def text0000 : List Nat := \[[^]]*\]", release, re.M)[0]
    checks = block_checks(first, release)
    if "SailProof.checked.1" not in checks:
        raise AssertionError("expected the first release proof to be reused")
    src = ("import VerifierChecks\nnamespace RegScript.RV64.SailProof.Sample\n" +
           first + "\ndef blocks := [text0000]\n" + checks +
           "end RegScript.RV64.SailProof.Sample\n")
    compile_module(work, "Sample", src, library=library)
    # Keep the selected proof fixed while changing the obligation.
    changed = re.sub(r"0x[0-9a-f]+", lambda m: f"0x{int(m[0], 16) ^ 1:08x}", src, count=1)
    for bad in (changed, src.replace("WordsChecked 0 text0000", "WordsChecked 1 text0000")):
        (work / "Sample.lean").write_text(bad)
        reject(work, "Sample", "check_text0000", library)


def reject_stale_jump(work, library):
    # Hold the release walk_step PC fixed while moving the jump table's targets.
    debug_link(work, "-gline-tables-only", reorder=True)
    image = (work / "Relink.lean").read_text()
    compile_module(work, "Reordered", image.replace("RegScript.RV64.Verifier", "RegScript.RV64.Reordered"),
                   library=library)
    release = (LEAN / "sail/VerifierWalkEntry.lean").read_text()
    proof = re.search(r"^theorem walk_jump .*?(?=\n\n)", release, re.M | re.S)[0]
    src = ("import VerifierWalkEntry\nimport Reordered\nnamespace RegScript.RV64.SailProof.Sample\n"
           "open Verifier\nset_option maxRecDepth 65536 in\n" + proof +
           "\nend RegScript.RV64.SailProof.Sample\n")
    compile_module(work, "Jump", src, library=library)
    (work / "Jump.lean").write_text(src.replace("open Verifier\n", "open Reordered\n"))
    reject(work, "Jump", "walk_jump", library)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sail-dir", type=Path, help="also test mismatched proof reuse")
    args = parser.parse_args()
    if args.sail_dir:
        with TemporaryDirectory() as temp:
            reject_stale_blocks(Path(temp), args.sail_dir.resolve())
            reject_stale_jump(Path(temp), args.sail_dir.resolve())
    with TemporaryDirectory() as temp:
        work = Path(temp)
        replay(work, False)
        original = (work / "Proposed.lean").read_text()
        for pattern, replacement, theorem in (
            (r"^  ⟨.*?⟩,\n", "", "complete"),
            (r"^(  ⟨\d+, )(\d+)", r"\g<1>0", "targets"),
            (r"^(def site .*? := ⟨\d+, )\d+", r"\g<1>0", "reader"),
            (r"^(def site .*? := ⟨\d+, \d+, )\d+", r"\g<1>0", "layout"),
        ):
            data = re.sub(pattern, replacement, original, count=1, flags=re.M)
            if data == original:
                raise AssertionError("missing test input")
            compile_module(work, "Proposed", data)
            reject(work, "Checked", theorem)


if __name__ == "__main__":
    main()

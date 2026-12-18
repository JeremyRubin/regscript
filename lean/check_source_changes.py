"""After lake build, check that C edits reach the Lean proofs through Clang."""

import json
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent


def first_error(proof):
    result = subprocess.run(["lake", "env", "lean", "--json", proof], cwd=LEAN,
                            text=True, stdout=subprocess.PIPE)
    messages = map(json.loads, result.stdout.splitlines())
    errors = [m for m in messages if m["severity"] == "error"]
    if result.returncode != 1 or not errors:
        raise RuntimeError(f"Expected Lean to reject the changed C for {proof.name}\n{result.stdout}")
    return min(errors, key=lambda m: m["pos"]["line"])


def check(root, module, unit, *changes):
    proof = root / "lean/RegScript" / f"{module}.lean"
    copyfile(LEAN / "RegScript" / proof.name, proof)
    subprocess.run(["lake", "env", "lean", proof], cwd=LEAN, check=True)

    source = root / unit
    original = source.read_text()
    for before, after, theorem in changes:
        if original.count(before) != 1:
            raise ValueError(f"Expected one occurrence of {before!r} in {unit}")
        source.write_text(original.replace(before, after))
        error = first_error(proof)
        if theorem is None:
            if "unsupported" not in error["data"]:
                raise RuntimeError(f"Expected an unsupported C body in {unit}, got {error}")
            continue

        # Supported edits must reach the semantic proof.
        lines = proof.read_text().splitlines()[:error["pos"]["line"]]
        declaration = next(line for line in reversed(lines) if line and not line[0].isspace())
        if f"theorem {theorem} " not in declaration:
            raise RuntimeError(f"Expected a proof failure in {theorem}, got {error}")


def main():
    with TemporaryDirectory(prefix="regscript-sources-") as directory:
        root = Path(directory)
        (root / "lean/RegScript").mkdir(parents=True)
        for pattern in ("interpreter/*.h", "interpreter/*.inc", "interpreter/verify.c",
                        "interpreter/memory.c", "p2mr-program-compression/z16.[ch]"):
            for path in ROOT.glob(pattern):
                target = root / path.relative_to(ROOT)
                target.parent.mkdir(exist_ok=True)
                copyfile(path, target)

        check(root, "Header", "interpreter/memory.c",
              ("byte > 15", "byte > 14", "early_width"),
              ("byte > 15", "byte >= 15", "early_width"))
        guard = "if (page < SLOTS)"
        check(root, "ZstdNativeOutput", "p2mr-program-compression/z16.c",
              ("(bit & 7) > 2", "(bit & 7) > 4", "slotAt_eq"),
              (guard, "if (page == SLOTS) return 0;\n    " + guard, None))
    print("Lean detected both C bound changes, the operator change and an unsupported page_slot body.")


if __name__ == "__main__":
    main()

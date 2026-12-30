"""Audit local Lake imports and count modules reachable from each entry point."""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:public |meta )*import (?:all )?([\w.]+)\b", re.M)


def closure(edges, roots):
    pending = list(roots)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in edges:
            raise ValueError(f"missing module {name}")
        if name not in seen:
            seen.add(name)
            pending.extend(edges[name])
    return seen


def audit(root):
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    groups = tomllib.loads((root / "proof-roots.toml").read_text())
    sources = [*root.glob("*.lean"), *(root / "RegScript").rglob("*.lean")]
    edges = {}
    for path in sources:
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        edges[module] = set()
        for dep in IMPORT.findall(path.read_text()):
            if dep.split(".")[0] in {"Lean", "Std", "Init"}:
                continue
            # Sail builds in its own workspace and validates its internal graph.
            if module.startswith("CheckSail") and (root / "sail" / (dep.replace(".", "/") + ".lean")).is_file():
                continue
            edges[module].add(dep)
    for name, deps in edges.items():
        if missing := deps - edges.keys():
            raise ValueError(f"{name} imports missing modules {sorted(missing)}")
    TopologicalSorter(edges).prepare()
    for item in lake["input_file"]:
        if not (root / item["path"]).is_file():
            raise ValueError(f"missing Lake input {item['path']}")

    libraries = [m for lib in lake["lean_lib"] for m in lib.get("roots", [lib["name"]])]
    executables = [exe["root"] for exe in lake["lean_exe"]]
    # Count a shared dependency once, giving the release first claim.
    seen = set()
    for label, roots in [
        ("release", lake["defaultTargets"]),
        ("other Lake libraries", libraries),
        ("executables", executables),
        *((label, group["roots"]) for label, group in groups.items()),
    ]:
        reached = closure(edges, roots)
        print(f"{label}: {len(reached - seen)} modules ({len(reached)} including shared imports)")
        seen.update(reached)
    if unused := edges.keys() - seen:
        raise ValueError(f"orphan modules: {sorted(unused)}")
    return [target["name"] for kind in ("lean_lib", "lean_exe") for target in lake[kind]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="also build every Lake library and executable")
    args = parser.parse_args()
    targets = audit(ROOT)
    if args.build:
        subprocess.run(["lake", "build", *targets, "RegScript.TimedHashlock",
                        "RegScript.Extensions.TxGet", "RegScript.Extensions.TapPath",
                        "RegScript.Extensions.Trim", "RegScript.Extensions.StreamingSha",
                        "RegScript.Extensions.Instructions"],
                       cwd=ROOT, check=True)

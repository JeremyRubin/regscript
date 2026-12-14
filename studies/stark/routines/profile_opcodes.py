"""Count routine-body instructions in the table and during a pinned proof replay."""
from argparse import ArgumentParser
import json
from pathlib import Path
from shutil import copy2
import subprocess
import sys
from tempfile import TemporaryDirectory

STUDY = Path(__file__).resolve().parents[1]
DEMO = STUDY.parents[1] / "demo"
sys.path.insert(0, str(STUDY))


def profile(program, upstream, workspace):
    # Instrument the two dispatch loops in a private copy. Both IF branches
    # occur in the definition scan, while execution counts only the chosen one.
    copy2(DEMO / "register_vm.py", workspace)
    patch = STUDY / "routines/profile.patch"
    subprocess.run(["patch", "-s", "-p1", "-i", str(patch)], cwd=workspace, check=True)
    sys.path[:0] = [str(workspace), str(DEMO)]
    import register_vm as vm
    from replay import upstream_fixture
    from routines.reference import evaluate

    _, chunks, _ = upstream_fixture(upstream)
    result = evaluate(program, b"".join(chunks))
    static, executed = vm.definition_counts, vm.execution_counts
    if sum(executed.values()) != result["body_dispatches"]:
        raise ValueError("opcode counts disagree with the VM dispatch total")

    policy_names = {kind.value: kind.name for kind in (*vm.PolicyOp, *vm.TimelockMode)}
    counts = {}
    for key in sorted(static.keys() | executed.keys(), key=lambda k: (-executed[k], k)):
        op, kind = key
        name = vm.Op(op).name if kind is None else "POLICY." + policy_names[kind]
        counts[name] = {"in_definitions": static[key], "executed": executed[key]}
    return {**result, "instructions_in_definitions": sum(static.values()), "opcodes": counts}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout containing the pinned Recursive Stwo proof")
    parser.add_argument("program", type=Path, help="decoded RegScript routine program")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="routine-opcodes-") as tmp:
        report = profile(args.program.read_bytes(), args.upstream, Path(tmp))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

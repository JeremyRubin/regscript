"""Compare decoded and executed opcode fixtures with the production C walks."""
from pathlib import Path
import os
import re
import shlex
import subprocess
import tempfile

PROOFS = Path(__file__).resolve().parent
INTERPRETER = PROOFS.parent
LEAN = INTERPRETER.parent / "lean"


def main():
    subprocess.run(["lake", "build", "+RegScript.Execute"], cwd=LEAN, check=True)
    generator = ["lake", "env", "lean", "--run", str(PROOFS / "Opcodes.lean")]
    roster = subprocess.check_output([*generator, "roster"], cwd=LEAN, text=True)
    enums = (INTERPRETER / "internal.h").read_text() + (INTERPRETER / "policy.h").read_text()
    defined = dict((name, int(value, 0)) for name, value in re.findall(
        r"\b((?:OP_|P_)[A-Z0-9_]+)\s*=\s*(0x[0-9a-fA-F]+|[0-9]+)", enums))
    policy = defined.pop("OP_POLICY")
    seen = set()
    for entry in roster.splitlines():
        _, name, head, secondary = entry.split()
        family = int(head) >> 4
        policy_op = name.startswith("P_")
        if ((family == policy) != policy_op or
                defined[name] != (int(secondary) if policy_op else family)):
            raise ValueError(f"wrong wire encoding for {name}")
        seen.add(name)
    if seen != defined.keys():
        raise ValueError(f"missing opcode cases: {sorted(defined.keys() - seen)}")

    with tempfile.TemporaryDirectory() as path:
        directory = Path(path)
        with (directory / "opcode_cases.h").open("w") as header:
            subprocess.run(generator, cwd=LEAN, check=True, stdout=header)
        sources = ["memory.c", "workspace.c", "hash.c", "values.c", "policy.c"]
        exe = directory / "check"
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c11", "-Wall",
                        "-Wextra", "-Werror", "-I", path, str(PROOFS / "opcodes.c"),
                        *(str(INTERPRETER / s) for s in sources), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], check=True)
    print(f"{len(seen)} defined opcodes matched across {len(roster.splitlines())} programs")


if __name__ == "__main__":
    main()
